# Localization of the hierarchy bound on the spherical code rate, as a statement

This is the statement that, for every $0<s<1$ and every level $r$, the [asymptotic spherical code rate](../spherical-code-maximum-and-rate.md) satisfies $R(s)\le L_r^{\rm loc}(s)$, where $L_r^{\rm loc}=\mathcal T L_r$ is the [Sidelnikov localization](sidelnikov-localized-rates.md) of the level rate: restricting a code to a sufficiently populated spherical cap and projecting replaces the threshold $s$ by any $0\le t\le s$ at the exponential cost $\tfrac12\log_2\frac{1-t}{1-s}$. The source writes $R_{\rm sph}$ for the rate $R$, and $\kappa_r$ for the level rate of the [interlaced objectives](interlaced-spherical-code-objectives.md) page with the infimum taken under the non-strict constraint $2\Gamma_r\ge s$; at a fixed level that equals $L_r$, since a weakly feasible tuple is approximated by strictly feasible ones with nearby $\Phi$ (p. 31, the remark after Theorem 1.2, and the proof of Lemma 7.5), and then $\overline\kappa_r=\mathcal T L_r=L_r^{\rm loc}$. Its arrays are indexed from one and the folder's from zero, which leaves $\Gamma$ and $\Phi$ unchanged. It has been claimed in OpenAI's *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2, as the spherical-cap reduction (12) applied to the hierarchy. The source is a preprint; no published version is listed. Salmon's Theorem 5.4 gives $R(t)\le L_r(t)$ for $0<t\le s$, as on the [hierarchy bound](spherical-code-rate-bounded-by-the-hierarchy.md) page. Cohn and Zhao state the cap step in exponential form: the exponential rate of the packing density of spherical caps is weakly increasing in the angle up to $\pi/2$ (their (2.5), from Levenshtein). With their cap density (2.3), whose rate in dimension $n$ is $\log\sin(\theta/2)$, this reads $R(s)\le R(t)+\tfrac12\log_2\frac{1-t}{1-s}$ for $0\le t<s<1$.

## Depends on

- [Asymptotic spherical code rate](../spherical-code-maximum-and-rate.md)
- [Sidelnikov localization of spherical code bounds](sidelnikov-localized-rates.md)

## Proof depends on

- [Spherical code rate bounded by the interlacing hierarchy, as a statement](spherical-code-rate-bounded-by-the-hierarchy.md)
- Sidelnikov's spherical-slice inequality, which the source cites for the cap reduction and which this graph has no page for.
- The endpoint $t=0$, which $\mathcal T$ admits but the hierarchy bound does not cover: $R(0)=0$, since unit vectors with pairwise non-positive inner products number at most $2n$ in dimension $n$, and $L_r(0)\ge0$. The source simply sets $\kappa_r(0)=0$ in (12).

## Expansion

Break the localization down: state the spherical-slice inequality and the cap-and-project argument, then the exponential cost it incurs, before applying it to each level of the hierarchy.

## Sources

- OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*, Chapter 2 (version of 6 August 2026; a preprint): §1, the spherical-cap reduction described before (10) and the identity (12) for $\overline\kappa_r$, pp. 30–31 (not read; unverified).
- A. Salmon, [*The Rate of the Delsarte Bound for Binary Codes and Spheres*](https://arxiv.org/abs/2610.21263), preprint (13 October 2026): §2, Definitions 2.1 and 2.3, and §5.1, (5.1), Lemma 5.3 and Theorem 5.4.
- H. Cohn and Y. Zhao, ["Sphere packing bounds via spherical codes"](https://arxiv.org/abs/1212.5966), *Duke Mathematical Journal* 163 (2014), 1965–2002: §2, (2.3)–(2.5), pp. 4–5 of the arXiv version of 20 December 2013.
