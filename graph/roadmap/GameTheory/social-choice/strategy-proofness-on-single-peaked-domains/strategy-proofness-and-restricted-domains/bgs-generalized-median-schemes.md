# Barbera-Gul-Stacchetti generalized median voter schemes

On a grid of multidimensional alternatives with single-peaked preferences, the strategy-proof rules that can reach every alternative are exactly the rules that apply a generalized median voter scheme separately to each coordinate of the voters' peaks.

**Setting.** Let $N=\{1,\dots,n\}$ and $B=\prod_{k=1}^K\{a_k,\dots,b_k\}$ with integers $a_k\le b_k$. For $x,y\in B$ the *minimal box* $\mathrm{MB}(x,y)$ is the set of $z\in B$ with $\min\{x_k,y_k\}\le z_k\le\max\{x_k,y_k\}$ for every $k$. A linear order $\succ$ on $B$ is *multidimensional single-peaked* with peak $\tau$ if for all distinct $y,z\in B$,

$$
y\in\mathrm{MB}(z,\tau)\ \Longrightarrow\ y\succ z .
$$

Let $\mathcal S$ be the set of all such orders and $f:\mathcal S^N\to B$ a social choice function. A social choice function is *strategy-proof* if no voter can obtain a strictly preferred outcome by misreporting, whatever the others report, and *onto* if every alternative is chosen at some profile.

**Theorem (Barberà-Gul-Stacchetti 1993).** $f$ is strategy-proof and onto if and only if $f$ is a generalized median voter scheme in the sense of [Generalized median voter scheme](generalized-median-voter-scheme.md): there are left-coalition systems $(\mathcal L_k(\alpha))_{\alpha}$, one per coordinate, with

$$
f_k(\succ_1,\dots,\succ_n)=\min\{\alpha : \{i : \tau(\succ_i)_k\le\alpha\}\in\mathcal L_k(\alpha)\}\quad (k=1,\dots,K).
$$

## Expansion

- Show strategy-proofness and ontoness imply unanimity and dependence on peaks only, using minimal-box single-peaked preferences that separate outcomes.
- Prove the outcome's k-th coordinate depends only on the k-th coordinates of the peaks, by comparing profiles that differ in one coordinate.
- Characterize each one-dimensional component by its left-decisive families and verify the monotonicity and endpoint conditions.
- Check conversely that every generalized median voter scheme is strategy-proof and onto.

## Depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Proof depends on

- [Generalized median voter scheme](generalized-median-voter-scheme.md)

## Sources

- [Barberà, Gul and Stacchetti (1993), Generalized median voter schemes and committees, Journal of Economic Theory 61, 262-289](https://doi.org/10.1006/jeth.1993.1069)
