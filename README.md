# Silver rate is sharp for gradient descent

Yechan Jeong and Youngjoon Hong

This repository formalizes the 33 numbered results of *Silver rate is sharp for gradient descent* in Lean 4. The formal proofs follow the manuscript [arXiv:2611.30100v3](https://arxiv.org/abs/2611.30100v3). The SHA-256 digest of the bytes in its source `main.tex` preceding the first `\section*{Statements and Declarations}` is
`99411c7f19e903803371bb8ffbdf55f98846367d2d41fee232783dd3eb8006f6`.

For every predetermined real schedule of length $n \ge 1$, the worst normalized best-iterate error on smooth convex functions is at least $c n^{-p}$, where $p = \log_2(1+\sqrt{2})$ and $c>0$ is absolute. The error at time $i$ is $2(f(x_i)-f(x_\star))/(L\lVert x_0-x_\star\rVert^2)$. The minimum is taken over $0 \le i \le n$ before the supremum over positive finite dimensions, convex functions with $L$-Lipschitz gradient, minimizers and distinct starting points. The remaining main results concern strongly convex objectives, the last iterate and infinite schedules.

## Reading the code

- [Main.lean](Manuscript/Main.lean) lists the statements in manuscript order. The names have the form `Manuscript.theorem_1_1` and `Manuscript.lemma_A_1`. Each comment identifies the proof steps and their implementations.
- [Definitions.lean](Manuscript/Definitions.lean) defines the function classes, iterates, random output law, thresholds, blocks and scalar coordinates. Index zero of a finite schedule stores the first step. In Sections 4–7, `D.b j` uses the paper's one-based convention.
- [Section4/Conclusion.lean](Manuscript/Section4/Conclusion.lean) proves the count bound by contradiction using the two estimates on the joint functional. It also combines earlier estimates at their points of use.
- [Outline.lean](Manuscript/Outline.lean) contains calculations from Sections 1 and 2 and supplementary claims, including the frequency estimate for the silver schedule. The count proof does not import this module.

## Reproduction

Use a Linux shell with Git, [elan](https://github.com/leanprover/elan) and Python 3.10 or later. From the checkout root run

```sh
lake exe cache get
bash scripts/verify.sh
```

The toolchain and the mathlib revision are pinned. The script runs the following checks. The build target includes Main and Outline.

```sh
lake build +Manuscript
lake env lean Audit.lean
lake env lean Dependencies.lean > dependencies.log
python3 -B scripts/check.py dependencies.log
```

For a separate kernel replay run `lake env leanchecker --verbose Manuscript`. To compare the saved citations with a local copy of the manuscript, append the path to `main.tex` to the Python command. The source manuscript is not required for the normal check.

[Audit.lean](Audit.lean) prints the 33 types and their axioms. [Dependencies.lean](Dependencies.lean) checks the transitive axioms of all local declarations. It rejects local axioms and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Correspondence with the manuscript

The size parameter $M$ bounds $H$, $\kappa/H$ and $N(H)$ from below. The extra lower bound on $W/n$ enters the upper estimate. The uniformity predicates spell out when $M$ may depend on $s$. Error terms use explicit bounds or a tolerance. The proof of Lemma 6.2 attaches the blocks one at a time by induction. Propositions 6.5 and 7.4 and Lemma B.2 select their block families before using the general assembly and compatibility lemmas. A scalar recurrence uses real multiplication where the block recurrence uses scalar multiplication of vectors.

Sections 2 and 4 define $S_I$ as the sum of the positive steps in $I$ and use $S_I+P$ in the logarithm defining $F(y)$, as in (4.4). To explain the upper bound of Section 5, Section 2 temporarily sets $P=0$ and assumes $S_I>0$. In this special case, `Outline.F0` is the functional and `Outline.monotonicity` proves `Outline.outlineBound`. If $F_0\ge0$ and the sums are positive for each cut up to the output time on the support of the law, this gives $pH^rN(H)\le U(0)\le\gamma n$. The count proof uses Proposition 4.2 with $P=X/\Lambda$. The merge before (2.4) uses $a,b>0$. The lemma `divisionAt` treats the special case of positive steps and $k+1<v<j-1$, so each side contains a step.

For logarithms of zero in expectation bounds the statements separate a positive-probability zero from the finite case. Integrated quadratic logarithms ignore a finite exceptional set. Cited external convergence results are outside this formalization.

[map.json](scripts/map.json) maps LaTeX labels to declarations in the Manuscript namespace. The first declaration for a result is its public statement. Other entries identify implementations, including versions with explicit constants. [refs.json](scripts/refs.json) stores the extracted proof citations. The checker traverses local dependencies in elaborated types and values, stopping at the first other numbered declaration on each path. It also checks the full paths behind citations, Figure 1 and the key intermediate steps. The checked-in [exceptions](scripts/exceptions.json) and [paths](scripts/witnesses.json) record the differences in both directions. Typical differences are implicit notation, bundled conclusions and intermediate numbered estimates. A changed or unexplained difference fails the check. This checks dependencies. Comparing the mathematics with the original prose also requires reading the statements and proof steps.

## License

The project code is licensed under [GPL-3.0-only](LICENSE). Dependencies retain their respective licenses.
