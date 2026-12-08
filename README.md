# Two-term separation for Thakur multizeta values and Carlitz multiple polylogarithms

For either the Thakur multizeta evaluation or the strict Carlitz multiple polylogarithm evaluated at all ones, two values with nonempty positive indices are proportional over the constant field exactly when their indices agree and their proportionality factor is one.

- [Read the paper (PDF)](paper/separation.pdf) or [download its LaTeX source](paper/separation.tex).
- [Read the Lean statement of the main theorem](lean/PublishedSeparation.lean) and the [formalization notes](lean/README.md).

The Lean proof uses three results from the literature as explicit hypotheses. They are weight grading, same-weight spanning, and the common coaction on both evaluations. [Chang, Theorem 2.2.1](https://doi.org/10.1112/S0010437X1400743X) · [Chang–Chen–Mishiba, Corollary 3.7](https://doi.org/10.1017/fmp.2023.26) · [Tsui, Theorem 4.2](https://arxiv.org/html/2609.30823v2#S4.SS1)

## Check the proof

With Lean 4.19.0 installed, run the following from the repository root.

```sh
cd lean
lake build
lake env lean Audit.lean
```
