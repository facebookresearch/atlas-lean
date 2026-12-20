# Time reversal preserves stationarity and ergodicity

Let $(Z_i)_{i\in\mathbb Z}$ be a two-sided stationary ergodic sequence of real random variables. Then the reversed sequence $(Z_{-i})_{i\in\mathbb Z}$ is stationary and ergodic. Its coordinate at time zero is still $Z_0$, so it has the same time-zero mean whenever $Z_0$ is integrable.

## Proof

Let $\mu$ be the input path law on $\mathbb R^{\mathbb Z}$ with its product Borel sigma-algebra, and let $\theta$ be the left shift. Since $\theta$ and its inverse preserve measurability, invariance under $\theta$ implies $\mu(\theta A)=\mu(A)$ for every measurable $A$. Also $\mu(A\triangle\theta A)=\mu(\theta^{-1}A\triangle A)$ by shift invariance. Thus the inverse shift preserves $\mu$ and has the same invariant events modulo null sets as the forward shift, so it is ergodic.

The reversal map $R$ given by $(Rz)_i=z_{-i}$ is a measurable involution and satisfies $\theta R=R\theta^{-1}$. The reversed path law is the law of $RZ$. Left-shift preimages under this law correspond via $R$ to inverse-shift preimages under $\mu$. This proves stationarity of the reversed law, and pulling back an invariant event modulo null sets proves its ergodicity.

## Depends on

- [Stationary ergodic sequences and their shifts](stationary-ergodic-sequences-and-their-shifts.md): the invertible left shift and the invariant-event characterization on two-sided paths.

## Sources

- László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in *Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141, [open copy](https://arxiv.org/pdf/0709.2330), §2.1, Theorem 1, proof Steps 1–2 (numbered pp. 2–3). This lemma makes explicit the time-reversal argument behind the backward ergodic average in Step 1, using the path shift from Step 2.
