# Polynomial recurrence and missing terms in consecutive-sum-free sequences

[Javi Lopez · 22 December 2026 · Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Public checks](https://github.com/Javilop/erdos-839-consecutive-sums/actions)

A partial result on [Erdős #839](https://www.erdosproblems.com/839).

Suppose no sum of two or more consecutive elements of a set of positive integers belongs to that set. Even if we insert arbitrary additional elements, we must omit a positive lower proportion of the terms of every strictly increasing integer sequence of the form

$$ b_n = s n + f(p(n)) + e_n. $$

Here $s>0$, $p$ is a real polynomial vector read modulo one, $f$ is bounded and continuous at some point of the support of the limiting distribution, and $e_n$ tends to zero in natural density. The constant may depend on the sequence. The article also proves a nilmanifold version. This does not resolve either general density question.

The key is to sum the **actual** elements, including insertions. Repeated pieces of the membership word give a cube of possible endpoints. On it the sum is a polynomial of degree at most two. Moving a block changes its contribution by its count times the distance moved. The article credits Yi Yu for the rotation-sequence argument and cites the uniform recurrence theorems of Bergelson and Leibman.

## Reproduction

Use Python 3.10 or later, a TeX installation with pdfLaTeX or Tectonic, Poppler, and Lean 4.36.0 with the pinned Mathlib dependency. From the repository root run

```sh
sha256sum --check SHA256SUMS     # macOS also supports shasum -a 256 -c SHA256SUMS
python3 -B checks/windows.py
bash checks/build.sh
cd formal
lake exe cache get
lake build
bash ci/check.sh
```

The Python checks enumerate 16,256 binary words of lengths 8 through 14 with the first bit set. They test strict growth of equal-length sums, all 243 eligible three-step copies ending at the last position, three altered cross-term rules, and 15,497 exact rounding examples with one-vertex perturbations. They are illustrative finite checks.

## Scope of Lean

[Transfer.lean](formal/Transfer.lean) contains eight finite implications. The first three cover translating a list, the second mixed difference and the upper-digit formula. The others cover the pair-count inequality, the signed phase estimate, preservation of a zero alternating sum after rounding, integrality at the target, and strict increase of a sum under termwise strict increase. [Audit.lean](formal/Audit.lean) checks their public statements. The verification script checks the axiom reports, rejects eight altered interfaces and runs fresh kernel replay.

The Ramsey argument, density extraction, recurrence and asymptotic results are written proofs. There is no computer assumption in the main theorem.

I used OpenAI Codex (GPT-6) extensively for the research, proof development, verification, programming and writing.

The code is available under the [MIT license](LICENSE). The article, explanatory text and original test data use [CC BY 4.0](LICENSE-DATA).
