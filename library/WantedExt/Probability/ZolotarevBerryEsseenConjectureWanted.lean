/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BerryEsseenConstant

/-!
# Zolotarev's conjecture for the i.i.d. Berry–Esseen constant

Records Zolotarev's conjecture `BerryEsseenConstant.value = BerryEsseenConstant.esseenConstant`
(optimization constant `19a`, the i.i.d. Berry–Esseen constant, distinct from the non-i.i.d.
constant `19b`) as a `theorem_wanted` target.
-/

@[expose] public section

namespace BerryEsseenConstant.ZolotarevConjectureWanted

/-- **Zolotarev's conjecture for the optimal i.i.d. Berry–Esseen constant.** Let $C_0$
(`BerryEsseenConstant.value`, catalogue entry `19a`, for i.i.d. summands) be the infimum of all
real numbers $C$ such that for every probability measure $\mu$ on $\mathbb{R}$ with mean $0$,
variance $1$ and finite third absolute moment $\beta_3 = \int |x|^3\,d\mu(x)$, and every positive
integer $n \ge 1$, the Kolmogorov distance between the distribution function of
$(X_1 + \dots + X_n)/\sqrt{n}$ (for i.i.d. $X_i \sim \mu$) and the standard normal distribution
function is at most $C \beta_3 / \sqrt{n}$. The conjecture (attributed to Zolotarev, 1967, and
also called Esseen's conjecture) is that $C_0$ equals Esseen's constant
$c_E = (\sqrt{10} + 3) / (6 \sqrt{2\pi})$ (`BerryEsseenConstant.esseenConstant`).

The set of admissible constants is proved nonempty (containing $42$) and bounded below by $0$ in
`MathlibExt.Probability.BerryEsseenConstant`. As of 13 December 2026, *Optimization Constants in
Mathematics* (constant 19a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`)
records the refereed range $c_E \le C_{19a} \le 0.4690$ (Esseen, 1956; Shevtsova, 2013) and
notes the unrefereed 2026 computer-assisted preprint and Lean 4 formalization of Kołodziejek and
Rodziewicz claiming $C_{19a} \le c_E$, pending independent verification. This `theorem_wanted`
target neither proves nor assumes the conjecture.

Source: C.-G. Esseen, *A moment inequality with an application to the central limit theorem*,
Skand. Aktuarietidskr. **39** (1956), 160–170; V. M. Zolotarev, *A sharpening of the inequality of
Berry–Esseen*, Z. Wahrscheinlichkeitstheorie verw. Geb. **8** (1967), 332–342; P. van Beek, *An
application of Fourier methods to the problem of sharpening the Berry–Esseen inequality*, Z.
Wahrscheinlichkeitstheorie verw. Geb. **23** (1972), 187–196; V. Yu. Korolev and I. G. Shevtsova,
*On the upper bound for the absolute constant in the Berry–Esseen inequality*, Theory Probab. Appl.
**54**(4) (2010), 638–658; I. G. Shevtsova, *On the absolute constants in the Berry–Esseen
inequality and its structural and nonuniform improvements*, Inform. Primen. **7**(1) (2013),
124–125; B. Kołodziejek and K. Rodziewicz, *The sharp iid Berry–Esseen inequality* (unrefereed
preprint and Lean 4 formalization, October–December 2026),
https://github.com/rodziewiczk/berry-esseen-iid-proof/tree/09da549eb3386047730dcc67c91f57e69582bdde;
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 19a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/19a.md. -/
public theorem_wanted zolotarevConjecture :
    BerryEsseenConstant.value = BerryEsseenConstant.esseenConstant

end BerryEsseenConstant.ZolotarevConjectureWanted
