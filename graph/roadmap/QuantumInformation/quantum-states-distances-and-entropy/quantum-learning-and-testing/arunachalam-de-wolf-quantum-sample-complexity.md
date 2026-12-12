# Arunachalam–de Wolf: quantum examples do not reduce PAC sample complexity

Arunachalam and de Wolf proved that quantum superposition examples give no asymptotic advantage for PAC learning: for nontrivial concept classes the optimal quantum sample complexity matches the classical one up to constant factors, in both the realizable and the agnostic settings.

**Theorem (Arunachalam–de Wolf, 2017/2018).** Let $\mathcal{C}$ be a class of concepts $c : \{0,1\}^n \to \{0,1\}$. Call $\mathcal{C}$ trivial if it contains only one concept, or exactly two concepts $c_0, c_1$ with $c_0(x) = 1 - c_1(x)$ for all $x$. A quantum example for a distribution $\mathcal{D}$ on $\{0,1\}^n$ and target $c$ is the state $\sum_x \sqrt{\mathcal{D}(x)}\,|x, c(x)\rangle$; an agnostic quantum example for a distribution $\mathcal{D}$ on $\{0,1\}^{n+1}$ is $\sum_{(x,b)} \sqrt{\mathcal{D}(x,b)}\,|x, b\rangle$.

(a) *Realizable.* There is $d_0$ such that for every concept class $\mathcal{C}$ of VC dimension $d + 1$ with $d \ge d_0$, every $\delta \in (0, 1/2)$ and every $\varepsilon \in (0, 1/20)$, every $(\varepsilon, \delta)$-PAC quantum learner for $\mathcal{C}$ uses

$$
\Omega\Bigl(\frac{d}{\varepsilon} + \frac{1}{\varepsilon}\log\frac{1}{\delta}\Bigr)
$$

quantum examples. The $d$-independent term holds for every nontrivial class, for all $\delta \in (0, 1/2)$ and $\varepsilon \in (0, 1/4)$.

(b) *Agnostic.* There is $d_0$ such that for every concept class of VC dimension $d \ge d_0$, every $\delta \in (0, 1/2)$ and every $\varepsilon \in (0, 1/10)$, every $(\varepsilon, \delta)$-agnostic quantum learner uses $\Omega\bigl(d/\varepsilon^2 + \varepsilon^{-2}\log(1/\delta)\bigr)$ quantum examples; the $d$-independent term holds for every nontrivial class, for all $\delta \in (0, 1/2)$ and $\varepsilon \in (0, 1/4)$.

Both bounds match the classical sample complexities $\Theta(d/\varepsilon + \varepsilon^{-1}\log(1/\delta))$ and $\Theta(d/\varepsilon^2 + \varepsilon^{-2}\log(1/\delta))$ up to constant factors. Nontriviality is needed: on a one-point domain the class of both constant concepts is trivial, has VC dimension $1$, and is learned exactly from one example for all $\varepsilon, \delta$.

## Expansion

The $\log(1/\delta)$ terms come from distinguishing two concepts: nontriviality supplies inputs $x_1, x_2$ and concepts agreeing on $x_1$ but not on $x_2$, and with $\mathcal{D}(x_1) = 1 - \varepsilon$, $\mathcal{D}(x_2) = \varepsilon$ the two $T$-example states have overlap $(1 - \varepsilon)^T$, which must be at most $2\sqrt{\delta(1 - \delta)}$. The $d$-dependent terms are proved by state identification: on a shattered set $\{s_0, \dots, s_d\}$ put mass $1 - 20\varepsilon$ on $s_0$ and $20\varepsilon/d$ on each other point, encode $2^k$ concepts with $k \ge d/4$ by a linear code of distance at least $d/8$, and bound the success probability of the optimal measurement for this symmetric ensemble by that of the pretty good measurement, computed by Fourier analysis of the Gram matrix on $\{0,1\}^k$. An information-theoretic argument gives slightly weaker bounds with a $\log(d/\varepsilon)$ loss.

Key unstated prerequisites needed before this node is ready for formalization:

- PAC and agnostic learning, VC dimension and the classical sample complexity bounds.
- Discrimination of quantum state ensembles, the Holevo–Helstrom bound and the pretty good measurement.
- Linear codes of constant rate and relative distance, and Fourier analysis of Gram matrices on the Boolean cube.

## Depends on

- [VC dimension as an extended supremum](../../../ComputerScience/computational-geometry/epsilon-nets-and-epsilon-samples/vc-dim-eq-i-sup-card.md)
- [Holevo–Helstrom theorem](../../quantum-operations/holevohelstrom-theorem.md)

## Proof depends on

- [VC dimension as an extended supremum](../../../ComputerScience/computational-geometry/epsilon-nets-and-epsilon-samples/vc-dim-eq-i-sup-card.md)
- [Holevo–Helstrom theorem](../../quantum-operations/holevohelstrom-theorem.md)

## Sources

- S. Arunachalam and R. de Wolf, “Optimal quantum sample complexity of learning algorithms”, *Journal of Machine Learning Research* 19 (2018), Paper 71, 1–36, [JMLR v19/18-195](https://jmlr.org/papers/v19/18-195.html) (Theorem 22 for the realizable bound with VC dimension $d+1$, Theorem 24 for the agnostic bound, Lemmas 10 and 11 for the $\log(1/\delta)$ terms, and the definition of trivial classes in Section 2.2; numbering of the arXiv version [arXiv:1607.00932](https://arxiv.org/abs/1607.00932)).
- S. Arunachalam and R. de Wolf, “Optimal quantum sample complexity of learning algorithms”, *32nd Computational Complexity Conference (CCC 2017)*, LIPIcs 79 (2017), 25:1–25:31, [doi:10.4230/LIPIcs.CCC.2017.25](https://doi.org/10.4230/LIPIcs.CCC.2017.25) (conference version).
