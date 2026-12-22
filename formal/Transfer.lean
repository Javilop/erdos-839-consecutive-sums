module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity

/-!
Selected finite implications for the word extraction, the cube argument and
the template obstruction. The Ramsey theorem and the existence of the
recurrent windows are used in the paper, not asserted as formal results.
-/
public section
namespace Audit

/-- A window in the word has mass (count, sum). Appending a copy of the
lower interval after a hop by d adds d times its count. -/
theorem merge (xs : List ℕ) (d : ℕ) :
    (xs.map (· + d)).sum = xs.sum + xs.length * d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-- The nonuniform cross term is needed even on a two-dimensional cube. -/
theorem cross_difference (A B C D w h : ℤ)
    (hD : D = C + (B-A) + h*w) : D - B - C + A = h * w := by
  rw [hD]
  ring

/-- Translation of a repeated lower subword by a set of upper digits.
No term of degree higher than two enters the recursion. -/
theorem upper_digit (D L m H t b : ℤ)
    (hD : D = H*b + L + (t*b)*m) :
    D = L + b * (H + t*m) := by
  rw [hD]
  ring

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

/-- Bad-window pair count by the excess over one point in each interval. -/
theorem pair_surplus (n r q δ pairs : α)
    (hnr : δ*n ≤ r) (hq : q ≤ δ*n/2)
    (hp : r - q ≤ pairs) : δ*n/2 ≤ pairs := by
  linarith

/-- One subdivides the nonempty cube into the positive and negative signs of
the alternating relation. Their cardinalities differ by one. -/
theorem phase_cell {a b θ ε p n k : α}
    (cnt : a = b + 1)
    (pos : |p - a*θ| ≤ a*ε) (neg : |n - b*θ| ≤ b*ε)
    (rel : p - n = k) : |k - θ| ≤ (a+b)*ε := by
  rw [abs_le] at pos neg ⊢
  subst a
  constructor <;> linarith

/-- The integer alternating sum is zero whenever its real lift vanishes
and the two error budgets sum to less than one. -/
theorem rounded_relation (k : ℤ) {a b p n : ℝ}
    (h : p - n = k) (hp : |p| ≤ a) (hn : |n| ≤ b)
    (e : a + b < 1) : k = 0 := by
  rw [abs_le] at hp hn
  have h1 : (k : ℝ) < 1 := by linarith
  have h2 : (-1 : ℝ) < k := by linarith
  have u : k < 1 := by exact_mod_cast h1
  have v : -1 < k := by exact_mod_cast h2
  omega

/-- Integrality after the template displacement. Error terms at both ends
are retained. The hypotheses here are the scaled inequalities. -/
theorem force_value {x Δ y : ℤ} {s l u v e f : ℝ}
    (he : |e| < 1/8) (hf : |f| < 1/8)
    (hu : |v - u| < 1/4) (hd : |s*l - Δ| < 1/4)
    (eq : (y : ℝ) - x = s*l + (v-u) + f - e) :
    y = x + Δ := by
  rw [abs_lt] at he hf hu hd
  have h₁ : (y : ℝ) < x + Δ + 1 := by linarith
  have h₂ : (x : ℝ) + Δ < y + 1 := by linarith
  have h₃ : y < x + Δ + 1 := by exact_mod_cast h₁
  have h₄ : x + Δ < y + 1 := by exact_mod_cast h₂
  omega

/-- A single target has at most one preimage per length. This is the strict
comparison of the componentwise sums for two starts. -/
theorem strict_blocks (xs ys : List ℕ)
    (h : List.Forall₂ (· < ·) xs ys) (ne : xs ≠ []) : xs.sum < ys.sum := by
  induction h with
  | nil => exact False.elim (ne rfl)
  | @cons a b xs ys hab h ih =>
    simp only [List.sum_cons]
    by_cases hz : xs = []
    · subst xs
      simp only [List.sum_nil]
      omega
    · have htail := ih hz
      omega

end Audit
