# The Complexity of Borda Policy Aggregation

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · Independent preprint

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof outline](PROOF.md) · [Source and scope](CROSSWALK.md) · [Verification](VERIFICATION.md)

## Problem source

Parand A. Alamdari, Soroush Ebadian and Ariel D. Procaccia, [*Policy Aggregation*](https://proceedings.neurips.cc/paper_files/paper/2024/file/7e670825a578392891ad40e93931b1e3-Paper-Conference.pdf#page=8), NeurIPS 2024, §6, p. 8, Borda count paragraph and footnote 5. The question asks how hard it is to maximize the **sum of percentile ranks** induced by uniform volume on the occupancy polytope. This is different from maximizing approval or approximating the score via quantile fairness.

## Result

Finding a maximizing policy is **NP-hard**, even for average reward with two actions, uniform transitions and distinct binary reward tables. Each agent receives a positive reward at no more than three state-action pairs. Individual ranks in the construction are linear or piecewise cubic, so even exact rank evaluation at rational policies is easy.

Given a simple graph with $m\ge1$ edges and maximum cut size $M$, the construction creates $4m$ agents. Its exact optimum, including stochastic policies, is

$$
\max_\pi \sum_i F_i(J_i(\pi)) = \frac{7m}{3}+\frac M2 .
$$

A private auxiliary state for each oriented edge lets a second agent penalize moving that coordinate away from zero. The remaining edge score lies below an expression affine in each endpoint separately, so one can round a policy to a cut without losing the bound. Every optimal policy is deterministic after isolated vertices are removed.

The threshold decision problem is NP-complete **on the explicitly graph-encoded family**. A deterministic polynomial-time approximation scheme returning explicit rational policies would imply one for cubic Max Cut. A feasible rational policy whose total score falls short of the optimum by less than $1/2$ yields a maximum cut by rounding. This bound concerns the returned policy, not a two-sided estimate of the optimum. No general NP-membership claim or hardness claim relative to an unrestricted volume oracle is made.

## Reproduction

Run these commands from the repository root with Python 3 and the Lean toolchain manager installed:

```bash
sha256sum -c SHA256SUMS
bash verification/replay.sh --python
(cd lean && lake exe cache get)
bash verification/replay.sh
```

The Lean 4.33.1 development verifies the algebraic reduction from the displayed cubic and nonnegative two-action occupancy rows to the cut threshold, including rounding and rigidity. [Verification notes](VERIFICATION.md) distinguish these results from the mathematical arguments for volume, occupancy balance, encoding and complexity.

## AI assistance and verification scope

AI tools assisted with the construction and proof, literature checks, writing, Lean formalization, Python tests and review. This independent preprint has not undergone external peer review. NeurIPS 2024 is the venue of the source question.

The Lean proof starts with a specified cubic formula and nonnegative two-action rows of common positive mass. It does not derive the continuous CDF from uniform occupancy volume, prove the Markov balance calculation or bit complexity, or formalize the external hardness results. The Python checks cover finite instances. Neither the scripts nor the compiled algebraic reduction are an end-to-end formal proof of NP-hardness.

## Citation and license

Please cite the independent preprint using the preferred citation in [CITATION.cff](CITATION.cff). The verification package is described there as software. See the [MIT license](LICENSE).
