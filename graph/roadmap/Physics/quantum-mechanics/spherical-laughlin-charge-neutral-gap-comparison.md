# Laughlin charge gap bounds the rescaled neutral gap

For every natural number $n\ge2$ set $Q=3(n-1)$. Then $n\Delta_{\mathrm n}(Q,n)/(n-1)\le\Delta_{\mathrm c}(Q,n)$. The factor $n/(n-1)$ is real.

## Depends on

- [Spherical Laughlin sector energies and gaps](spherical-laughlin-sector-energies.md)

## Proof depends on

- [Equality with the added-particle energy](spherical-laughlin-charge-gap-equals-added-particle-energy.md)
- [Particle-removal bound for spherical Laughlin sector energies](spherical-laughlin-particle-removal-bound.md), which gives both inputs below

The sector ground kernel has complex dimension one. For a unit vector $x$ in the $(n+1)$-particle sector let $O(x)=\sum_j\|\operatorname{proj}_{K_{Q,n}}a_jx\|^2$. The two inputs are the particle-removal energy recursion $(n-1)\mathcal E_Q(x)\ge\Delta_{\mathrm n}(Q,n)(n+1-O(x))$ at zero $n$-sector ground energy and the rank-one fermionic overlap bound $O(x)\le1$.

## Expansion

The [particle-removal bound](spherical-laughlin-particle-removal-bound.md) gives both inputs, with $k = n+1$: the recursion, and the overlap bound $O(x) \le \dim K_{Q,n}$. What remains is the identification of the zero modes, that $K_{Q,n}$ is a line, spanned by the Laughlin vector in occupation coordinates. Then, as $U_{Q,n+1}$ is not empty ($Q + 1 = 3n - 2 \ge n + 1$ for $n \ge 2$), $(n-1)E_0(Q,n+1) \ge n\,\Delta_{\mathrm n}(Q,n)$, and the [equality with the added-particle energy](spherical-laughlin-charge-gap-equals-added-particle-energy.md) gives the statement.

## Sources

- OpenAI Math, [*A Fock-space inequality and the Laughlin spectral gap*, “Charge versus neutral gap at fixed flux”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Fock-space-inequality-and-the-Laughlin-spectral-gap-September-24-2026/build/sections/06-gap.tex#L102-L122).
- M. Lemm, B. Nachtergaele, S. Warzel, and A. Young, *Recursive spectral relations and the charge vs neutral gap in fractional quantum Hall systems*, Journal of Mathematical Physics **67** (2026), 011901, [doi:10.1063/5.0292975](https://doi.org/10.1063/5.0292975); [arXiv v1](https://arxiv.org/abs/2507.18814v1), Theorem 2.1(I), Lemma 2.3 and (2.10), as cited by the spherical specialization.
- [OpenAI Math: `charge_neutral_gap`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Laughlin/UniformGap.lean#L18-L27)
- [Comparison contracts and deduction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Laughlin/Charge/Comparison.lean#L8-L44)
- [Particle-removal recursion](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Laughlin/Charge/Recursion.lean#L45-L69)
- [Rank-one bound from the fermionic frame estimate](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Laughlin/Charge/Overlap.lean#L107-L141)
- [Kernel rank and vanishing ground energies](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Laughlin/Charge/LaughlinGround.lean#L73-L103)
