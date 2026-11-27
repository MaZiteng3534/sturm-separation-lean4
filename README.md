# Sturm Separation Theorem in Lean 4

Machine-verified formalization of the Sturm separation theorem — in a strengthened
form that drops the classical ODE hypothesis.

## Result

- `thm_expelling` — if `y₁` has consecutive zeros at `a < b` and `W(y₁, y₂)` never
  vanishes on `[a, b]`, then `y₂` vanishes somewhere in `(a, b)`.
- `conj_complete` — that zero is unique in `(a, b)`.
- **Zero `sorry`**, 12 lemmas + 2 theorems, ~200 lines.

## On the hypotheses

The textbook Sturm separation theorem assumes `y₁, y₂` are solutions of the same
second-order linear ODE. This formalization assumes only `ContDiff ℝ 1` and a
non-vanishing Wronskian on `[a, b]` — strictly weaker hypotheses.

Sketch: if `y₂` had no zero it would keep its sign, so `y₂ a * y₂ b > 0`;
consecutive zeros force `y₁' a * y₁' b < 0`; hence `W(a) * W(b) < 0`, and
continuity of `W` gives a zero inside `(a, b)`, contradicting the hypothesis.

## Repository layout

|
 Path 
|
 Content 
|
|
---
|
---
|
|
`MainTheorem.lean`
|
 Formalization: definitions, 12 lemmas, 2 theorems 
|
|
`RequestProject/SturmSeparation.lean`
|
 Problem specification submitted to the prover 
|
|
`paper/`
|
 Technical report (PDF) and LaTeX source 
|

## Paper

[Technical report (PDF)](paper/MaZiteng-Sturm-Separation-Lean4.pdf) —
*An AI-Assisted Formalization of the Sturm Separation Theorem in Lean 4*

The report documents the formalization, the LLM-assisted proof workflow, and a
taxonomy of the failure modes encountered.

## Build

```bash
lake exe cache get   # fetch prebuilt Mathlib oleans
lake build
```

Toolchain: see `lean-toolchain`. Mathlib revision: see `lake-manifest.json`.

## Note

Proofs were produced with an AI prover and then repaired against compiler errors;
the specification, lemma decomposition and failure triage are manual.

lake build



