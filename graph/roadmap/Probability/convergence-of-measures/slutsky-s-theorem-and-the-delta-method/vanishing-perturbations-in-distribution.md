# Vanishing perturbations preserve convergence in distribution

Let $E$ be a second-countable seminormed abelian group with its Borel $\sigma$-algebra, and let $\mathcal F$ be a countably generated filter on an index set $I$. On a probability space $(\Omega,P)$ let $X_i,Y_i:\Omega\to E$ be almost everywhere measurable for each $i\in I$. Let $Z$ be an almost everywhere measurable $E$-valued random variable on a possibly different probability space.

Suppose the laws of $X_i$ converge weakly to the law of $Z$ along $\mathcal F$, and $Y_i-X_i$ converges in probability to zero along $\mathcal F$, that is, for every $\varepsilon>0$,

$$
P\{\omega:\|Y_i(\omega)-X_i(\omega)\|\ge\varepsilon\}\longrightarrow 0.
$$

Then the laws of $Y_i$ also converge weakly to the law of $Z$ along $\mathcal F$.

## Sources

- The Mathlib community, *mathlib4*, [`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean#L191-L195), with the probability spaces and convergence convention on lines 49–69 and the group assumptions on line 185.
