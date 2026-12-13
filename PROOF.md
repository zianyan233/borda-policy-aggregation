# The complexity of the Borda rule in policy aggregation

## Source and exact problem

Alamdari, Ebadian and Procaccia, [Policy Aggregation, NeurIPS 2024, §6 p. 8](https://proceedings.neurips.cc/paper_files/paper/2024/file/7e670825a578392891ad40e93931b1e3-Paper-Conference.pdf#page=8), explicitly leave computational complexity of Borda count open and suspect NP-hardness in footnote 5. The question concerns the exact maximum of the **sum** of the agents' ranks, not counting the agents above some approval threshold. The paper's Theorem 5 is for approval. Its Theorem 6 gives an approximation guarantee, not a complexity classification of the Borda optimizer. The [arXiv text](https://arxiv.org/abs/2411.03651) retains this open question.

For each voter $i$ let $F_i(v)$ be the fraction of the state-action occupancy polytope (in its affine hull) on which the expected return is at most $v$, as in Definition 4. The policy $\pi$ has score $B(\pi)=\sum_i F_i(J_i(\pi))$. Policies can be stochastic. Only the usual nonconstant-reward agents occur below. There are no atoms, so using strict ranks instead of weak ranks does not change the proof.

**Result.** Maximizing this exact score is NP-hard, even with two actions, uniform independent transitions, binary reward tables, no duplicate voters, at most three rewarded state-action pairs per voter, and explicit piecewise-cubic (or linear) CDFs. The decision version on the graph-encoded family below is NP-complete. This does not assert membership in NP for arbitrary instances. There is no deterministic PTAS returning an explicit rational policy unless P = NP. The argument does not posit a black box for exact volumes of arbitrary polytopes; all ranks that occur here are computable exactly in polynomial time at rational policies.

## Uniform occupancies

Start from a finite nonempty unweighted simple graph $G=(V,E)$ with $m\ge 1$ edges. Isolated vertices may be deleted. Give every vertex a state, and give every oriented edge $(u,v)$ a private state; both orientations are used. Thus there are $s=|V|+2m$ states. From every state and either action, the transition to every state has probability $1/s$. As in Appendix B of the source, the average-reward occupancy rows are $(1-x_i,x_i)/s$, where $x_i$ is the probability of action 1 at state $i$. Each $x_i$ ranges freely over $[0,1]$, since every policy induces this uniform state marginal. The same holds for discounted rewards with a uniform initial distribution and any fixed rational $0<\gamma<1$, by the source's Definition 7. If the discount sum is instead indexed from the first power of $\gamma$, both the policy return and the reference return on the occupancy set scale by $\gamma$; consistent normalization cancels it. The average-reward proof does not need this convention.

The embedding of the unit cube into this affine space is injective and has orthogonal columns of equal norm $\sqrt{2}/s$, so the constant volume factor cancels in a ratio. Therefore under the reference distribution the coordinates are independent uniform variables. We multiply all returns by $s$ for clarity, without changing ranks. Rescaling individual returns to $[0,1]$ likewise does not change them. The raw binary reward tables, rather than their optionally normalized entries, are the input.

## Private guards

Write $x_v$ for the vertex coordinate, $z_{uv}$ for the private coordinate. On oriented edge $(u,v)$ supply two agents, with all unlisted rewards zero:

1. The first pays one on $(u,1),(v,0),((u,v),1)$. Its scaled return is $1+x_u-x_v+z_{uv}$.
2. The guard pays one only on $((u,v),0)$. Its rank is its scaled return $1-z_{uv}$.

Each state in a listed triple is distinct. The first rank is $H(1+x_u-x_v+z_{uv})$, where $H$ is the CDF of the sum of three independent uniform variables on $[0,1]$. There are $4m$ distinct voters. The probabilities and the complete transition and reward tables have polynomial bit size.

For $r_+=\max\{r,0\}$,
$$
H(t)=\frac{t_+^3-3(t-1)_+^3+3(t-2)_+^3-(t-3)_+^3}{6}.
$$
Indeed the volume of the nonnegative orthant simplex with sum at most $t$ is $t_+^3/6$ by two successive integrations. Subtract portions where one coordinate exceeds 1, add pair intersections and subtract the triple intersection. Translation gives the displayed formula. On the three unit intervals in $[0,3]$, its derivative is respectively $t^2/2$, $3/4-(t-3/2)^2$, and $(3-t)^2/2$. Thus raising any private coordinate by $z\ge0$ from zero increases its first voter's rank by at most $3z/4$ but reduces the guard's rank by $z$. This makes zero compulsory at every optimum, and bounds the loss due to arbitrary private coordinates by at least $\sum z/4$.

## An exact cut envelope

For an edge, set $x=x_u$, $y=x_v$ and $t=|x-y|$. At both private coordinates zero the four-voter sum is
$$
2+H(1+t)+H(1-t)
=\frac73+t^2-\frac12t^3
=\frac73+\frac t2-\frac{t(1-t)^2}2.
$$
Let $p(x,y)=x+y-2xy$. If $x\le y$, then $p-t=2x(1-y)\ge0$. Hence the four-voter contribution is at most $7/3+p(x,y)/2$. Equality requires both private coordinates zero and both vertex coordinates in $\{0,1\}$: in the ordered case, $t(1-t)^2$ and $x(1-y)$ must vanish. This argument also covers $x=y$.

Let $P(x)=\sum_{uv\in E}p(x_u,x_v)$. It is affine in any one coordinate with all others fixed. Set each coordinate in turn to the endpoint giving the larger value; no step decreases $P$. The difference between choosing 1 and 0 at vertex $i$ is $\sum_{j\sim i}(1-2x_j)$, so these comparisons are polynomial-time on rational inputs. The result $c$ is a cut with size at least $P(x)$. Writing $M$ for the maximum cut size,
$$
B(x,z)\le \frac{7m}3+\frac{P(x)}2
\le \frac{7m}3+\frac{\mathrm{cut}(c)}2
\le \frac{7m}3+\frac M2.
$$
Every cut attains its corresponding bound with Boolean vertex coordinates and all private coordinates zero. It follows that $\max B=7m/3+M/2$. Every maximizing policy is Boolean at all nonisolated vertices and all private states. This also avoids any assumption of a rational optimizer for unrelated instances. A Pareto requirement cannot change this answer: each nonconstant return has a strictly increasing rank over its support, so every optimizer here is Pareto optimal.

## Consequences and limits

Threshold $7m/3+t/2$ is attained or exceeded exactly when a cut of size at least $t$ exists. [Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1) prove NP-completeness of Simple Max Cut. The reduction and the cut certificate give NP-completeness on the explicitly graph-encoded family. An additive-error policy strictly within $1/2$ in total score also yields a maximum cut after rounding, because cut sizes are integers. This additive gap is not a constant when expressed in score per voter.

Since $M\ge m/2$ by $x_i=1/2$ and rounding, $\max B\le(31/6)M$. The cut extracted above loses at most $2(\max B-B)$ from optimum. Thus a policy with relative loss $\varepsilon$ gives a cut with relative loss at most $31\varepsilon/3$. The [APX-completeness of Maximum Cut for cubic graphs](https://doi.org/10.1016/S0304-3975(98)00158-3) therefore excludes a deterministic polynomial-time approximation scheme returning rational policies unless P = NP. The statement does not rule out constant-factor approximations, contest the original quantile guarantee, or presume that an arbitrary exact-volume oracle is simulable in polynomial time.

## Verification boundaries

The formal target starts at an explicit CDF and nonnegative two-column occupancy rows with common positive sum. It includes both private voters, both orientations, the sharp pointwise inequality, endpoint rigidity, global rounding, both directions of the exact threshold and the approximation transfer. Geometric volume, the original Markov chain interpretation, input encoding, and the external complexity theorems are mathematical arguments, not part of the core formalization.

The exact scripts separately integrate clipped square sections and verify the CDF against the cubic formula, test the actual reward tables and occupancy constraints, and enumerate small cuts, binary and ternary policies. Finite tests do not establish the universal theorem.
