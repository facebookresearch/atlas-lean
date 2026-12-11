# Zero-free half-planes from one-sided bounds for weighted Chebyshev sums on windows

For a Dirichlet character $\chi$ and a real number $y \ge 1$ let

$$\psi^\sharp(y, \chi) = \sum_{1 \le n \le y} \Lambda(n)\, \chi(n) \Bigl(\frac{y}{n} - 1\Bigr),$$

where $\Lambda$ is the von Mangoldt function, and put

$$G_\chi(y) = \psi^\sharp(y, \chi) - y \log y + (1 + \gamma)\, y$$

if $\chi$ is the trivial character modulo $1$, with $\gamma$ Euler's constant, and

$$G_\chi(y) = \psi^\sharp(y, \chi) + y\, \frac{L'(1, \chi)}{L(1, \chi)}$$

if $\chi$ is nonprincipal, that is, not the trivial character of its modulus.

Let $(\chi_i)_{i \in I}$ be a finite family of Dirichlet characters, each of which is either the
trivial character modulo $1$ or a nonprincipal character, let $a_i > 0$ for $i \in I$, and let
$G(y) = \sum_{i \in I} a_i \operatorname{Re} G_{\chi_i}(y)$. Let $0 < \theta < 1$, $\delta > 0$ and
$C \in \mathbb{R}$, and suppose that for every $Y_0 \ge 1$ there is $Y \ge Y_0$ with

$$G(y) \le C\, y^\theta \qquad \text{for all } y \in [Y, Y^{1 + \delta}].$$

Then $L(s, \chi_i) \ne 0$ for every $i \in I$ and every complex number $s$ with
$\operatorname{Re} s > \theta$; for the trivial character modulo $1$, whose $L$-function is the Riemann
zeta function, the pole $s = 1$ is excluded.

The bound is required only on the windows $[Y, Y^{1+\delta}]$, at arbitrarily large $Y$, not for all
large $y$.

As of 7 December 2026, this statement is not proved in this library.

## Depends on

- [Dirichlet character of a given modulus](../conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md), for Dirichlet characters, of a positive modulus
- [Meromorphic continuation of Hecke L-functions](../hecke-l-function-meromorphic-continuation.md), for the continued $L$-functions of the nonprincipal characters, whose values $L(1, \chi)$ and $L'(1, \chi)$ and whose zeros the statement involves, and, in its case $K = \mathbb{Q}$, $\chi = 1$, $\tau = 0$, for $\zeta$, the $L$-function of the trivial character modulo $1$, holomorphic on $\mathbb{C}$ except for a simple pole at $s = 1$
- [Stieltjes constants exist, and the zeroth is Euler's constant](../../riemann-zeta/stieltjes-constants/ramanujan-part1-ch7-entry13-bernoullipol.md), for Euler's constant $\gamma$, the limit of $\sum_{j \le m} 1/j - \log m$ (the case $k = 0$)
- [Von Mangoldt function](../../../arithmetic-functions/multiplicative-functions/von-mangoldt-function.md), for the function $\Lambda$ in the weighted Chebyshev functions $\psi^\sharp$

## Sources

- Formal proof: L. Alpöge's Lean library of 20 November 2026 at commit 79c751e0b0a5ea3bbfc20198c852fa85f28661e6 of the repository leanprover-community/riemann-hypothesis (<https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>), distributed there under the Apache License 2.0 (archive hash 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, the sha256 of its source archive `lean.tar.gz`, as A. Sutherland's verification record, <https://math.mit.edu/~drew/grh/>, page last updated 27 November 2026, gives it). In their joint statement of 21 November 2026, the Lean FRO and the Mathlib Initiative write: "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." (https://leanprover-community.github.io/blog/posts/riemann-hypothesis/); that certification is reported by that source and was not checked here. The paths cited below are those of the library at that commit. The statement of this page is `Deduction.zeroFree_of_rpow_window` (`src/Development/AutomorphicArithmetic/DedekindLFunctions/LandauTheorems/ZeroFreeOfRpowWindow.lean`, lines 11–14), for the families `Deduction.CharFamily` with the functions `ramp` ($\psi^\sharp$), `Gchi` ($G_\chi$), `Gm` ($G$) and the conclusion `ZeroFree` of `src/Development/AutomorphicArithmetic/DedekindLFunctions/CharFamily.lean`, lines 10–40. In the library it is reached there through `Deduction.lemmaL` (`LandauTheorems/lemmaL.lean`, lines 13–22), with the Laplace transform and its poles in `Deduction.poleData` (`LandauTheorems/poleData.lean`, line 248). The inputs are consumed as Mathlib theorems: the identity of the logarithmic derivative, `DirichletCharacter.LSeries_twist_vonMangoldt_eq`, for the nonprincipal characters at `LandauTheorems/mellinGchiOfNeOne.lean`, lines 126–128, and its form for $\zeta$, `ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div` (the case of the modulus $1$), for the trivial character at `LandauTheorems/mellinGchiModOne.lean`, lines 191–193; the holomorphy of $L(s, \chi)$ for nonprincipal $\chi$ (`DirichletCharacter.differentiable_LFunction`) and $L(1, \chi) \ne 0$ (`DirichletCharacter.LFunction_apply_one_ne_zero`) at `poleData.lean`, lines 231–232; the simple pole of $\zeta$ at $s = 1$ (`differentiableAt_riemannZeta`, `riemannZeta_residue_one`) at lines 165–167, and its Laurent constant term $\gamma$ (`tendsto_riemannZeta_sub_one_div`, giving `deriv g 1 = γ` for $g(s) = (s - 1)\zeta(s)$) at lines 168–176, used at line 218, so that $s = 1$ is a removable singularity of the corrected transform $\Phi$, not one of its poles (lines 149–176 and 204–218); the non-vanishing on $\operatorname{Re} s \ge 1$ in `Deduction.charFamily_LFunction_ne_zero_of_one_le_re` (`LandauTheorems/CharFamilyLFunctionNeZeroOfOneLeRe.lean`, lines 9–20), which splits into the trivial character modulo $1$ (`riemannZeta_ne_zero_of_one_le_re`, lines 13–19) and the nonprincipal characters (`DirichletCharacter.LFunction_ne_zero_of_one_le_re`, line 20), applied at `lemmaL.lean`, line 19, and at `poleData.lean`, lines 342–343 and 375–376, with `riemannZeta_ne_zero_of_one_le_re` also at line 216. The windowed argument is `Deduction.landau_window` (`LandauTheorems/landauWindow.lean`, lines 83–165): the combined bound is `landau_window_key` (lines 40–73, from `landau_window_ineq` and `landau_tails`), which obtains the particular $k$ at lines 46 and 53–56, the case split is `landau_dichotomy` (`LandauTheorems/LandauDichotomy.lean`, lines 24–28), the shifted-centre case is lines 91–133 (with `landau_nearest`, `landau_pole_asym` and the Cauchy estimate `landau_cauchy`, `LandauTheorems/LandauCauchy.lean`, lines 9–33, which applies Mathlib's `DifferentiableOn.hasFPowerSeriesOnBall` and `norm_cauchyPowerSeries_le` and is used at `landauWindow.lean`, line 114, and `LandauPoleAsym.lean`, line 52) and the real-pole case, with its positive residue, lines 134–165; both end in `landau_window_contra` (line 20), whose choice of a small $\eta > 0$, with the bound for every $k \ge U = \log Y$, is `Deduction.landau_growth_contra` (`LandauTheorems/LandauGrowthContra.lean`, lines 9–15). The library's other Landau-type criterion, `Formalism.HC.Landau.zero_free_of_Chebyshev_growth` (`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/Landau.lean`, line 538), which assumes the bound for all large $y$, is used there only through `Formalism.HC.level_of_tiedAll` and `Formalism.HC.zeroFreeOn_of_tiedAll` (`TotientGaloisClasses/TopWin.lean`, lines 117–134), on which the main theorems do not depend.
