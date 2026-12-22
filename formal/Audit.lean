module
public import Transfer
public section
namespace Interface
theorem merge (xs : List ℕ) (d : ℕ) :
    (xs.map (· + d)).sum = xs.sum + xs.length * d := Audit.merge xs d

theorem cross_difference (A B C D w h : ℤ)
    (hD : D = C + (B-A) + h*w) : D - B - C + A = h * w := Audit.cross_difference A B C D w h hD

theorem upper_digit (D L m H t b : ℤ)
    (hD : D = H*b + L + (t*b)*m) :
    D = L + b * (H + t*m) := Audit.upper_digit D L m H t b hD

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]

theorem pair_surplus (n r q δ pairs : α)
    (hnr : δ*n ≤ r) (hq : q ≤ δ*n/2)
    (hp : r - q ≤ pairs) : δ*n/2 ≤ pairs := Audit.pair_surplus n r q δ pairs hnr hq hp

theorem phase_cell {a b θ ε p n k : α}
    (cnt : a = b + 1)
    (pos : |p - a*θ| ≤ a*ε) (neg : |n - b*θ| ≤ b*ε)
    (rel : p - n = k) : |k - θ| ≤ (a+b)*ε := Audit.phase_cell cnt pos neg rel

theorem rounded_relation (k : ℤ) {a b p n : ℝ}
    (h : p - n = k) (hp : |p| ≤ a) (hn : |n| ≤ b)
    (e : a + b < 1) : k = 0 := Audit.rounded_relation k h hp hn e

theorem force_value {x Δ y : ℤ} {s l u v e f : ℝ}
    (he : |e| < 1/8) (hf : |f| < 1/8)
    (hu : |v - u| < 1/4) (hd : |s*l - Δ| < 1/4)
    (eq : (y : ℝ) - x = s*l + (v-u) + f - e) :
    y = x + Δ := Audit.force_value he hf hu hd eq

theorem strict_blocks (xs ys : List ℕ)
    (h : List.Forall₂ (· < ·) xs ys) (ne : xs ≠ []) : xs.sum < ys.sum := Audit.strict_blocks xs ys h ne

end Interface

#print axioms Audit.merge
#print axioms Audit.cross_difference
#print axioms Audit.upper_digit
#print axioms Audit.pair_surplus
#print axioms Audit.phase_cell
#print axioms Audit.rounded_relation
#print axioms Audit.force_value
#print axioms Audit.strict_blocks
