# Filtration-consistent nonlinear expectations

Let $(\Omega, \mathcal{F}, P)$ be a probability space with a filtration $(\mathcal{F}_t)_{t \ge 0}$, and let $T \ge 0$; only the $\sigma$-algebras $\mathcal{F}_t$ with $t \le T$ enter below. For a sub-$\sigma$-algebra $\mathcal{G}$ of $\mathcal{F}$, write $L^2(\Omega, \mathcal{G}, P)$ for the square-integrable random variables that have a $\mathcal{G}$-measurable version, identified when they agree almost surely, and $\mathbf{1}_A$ for the indicator of an event $A$. A *nonlinear expectation* is a functional $\mathcal{E} : L^2(\Omega, \mathcal{F}_T, P) \to \mathbb{R}$ that is

1. *strictly monotone*: if $X_1 \ge X_2$ almost surely, then $\mathcal{E}[X_1] \ge \mathcal{E}[X_2]$, and then $\mathcal{E}[X_1] = \mathcal{E}[X_2]$ only if $X_1 = X_2$ almost surely;
2. *constant preserving*: $\mathcal{E}[c] = c$ for every constant $c$.

It is *$\mathcal{F}$-consistent*, an *$\mathcal{F}$-expectation*, if for every $X \in L^2(\Omega, \mathcal{F}_T, P)$ and every $t \in [0, T]$ there is $\eta \in L^2(\Omega, \mathcal{F}_t, P)$ with

$$
\mathcal{E}[X \mathbf{1}_A] = \mathcal{E}[\eta \mathbf{1}_A] \quad \text{for all } A \in \mathcal{F}_t .
$$

## Remarks

The source's claims beyond the statement above. The $\eta$ of the consistency condition is determined by $X$ and $t$ up to almost sure equality (Lemma 3.1). The source names it the conditional $\mathcal{F}$-expectation of $X$ given $\mathcal{F}_t$ and writes it $\mathcal{E}[X \mid \mathcal{F}_t]$ (Definition 3.2). It calls an adapted process $(X_t)_{0 \le t \le T}$ with $E \int_0^T X_t^2 \, dt < \infty$ an $\mathcal{E}$-martingale when $X_s = \mathcal{E}[X_t \mid \mathcal{F}_s]$ for all $0 \le s \le t \le T$ (Definition 5.1 on p. 12, with the space of these processes defined on p. 3, under the standing assumptions (4.1) and (4.4) on $\mathcal{E}$ of its Section 5).

## Depends on

- The definitions use only the notions introduced on this page.

## Proof depends on

None.

## Sources

- F. Coquet, Y. Hu, J. Mémin and S. Peng, “Filtration-consistent nonlinear expectations and related g-expectations”, *Probability Theory and Related Fields* 123 (2002), 1–27, <https://doi.org/10.1007/s004400100172>; publisher-hosted version of record (Springer): Section 3, Definitions 3.1 and 3.2 and Lemma 3.1 with its proof, and Section 5, Definition 5.1.
