/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.SingleCausalProfileLikelihood

/-!
# Joint likelihood mapping: the JLIM statistic

Two traits are measured in non-overlapping samples at the same $M$ SNPs: a primary trait with
z-scores $Z = (z_1, \dots, z_M)$ and a secondary trait with z-scores $W = (w_1, \dots, w_M)$, and
each trait is assumed to have at most one causal variant in the locus. For an LD matrix $S$ with
entries $r_{ij} = S_{ij}$ and a resolution $\theta$, the LD neighbourhood $N_\theta(i)$ of SNP $i$
(`ldNeighbourhood`) is the set of SNPs $j$ with $r_{ij}^2 > \theta$. The primary trait uses the LD
matrix $S_1$ of a reference panel and the secondary trait the LD matrix $S_2$ of its own cohort.
The profile likelihood $L(i)$ that SNP $i$ is the causal variant (`profileLik`) is the likelihood
of the single-causal-variant model at the non-centrality $\lambda = z_i$; for a positive definite
$S$ with unit diagonal, `SingleCausalProfileLikelihood.causalLogLik_profile` shows that this
non-centrality maximises the likelihood.

The JLIM statistic (`jlimStatistic`) sums, over the primary LD neighbourhood of a SNP $m^*$, the
profile likelihood of the primary trait times the log-likelihood ratio between the secondary fit
at a SNP and the best secondary fit outside that SNP's secondary LD neighbourhood.
`jlimStatistic_eq` writes it in terms of squared z-scores: for positive definite $S_1$ and $S_2$
with unit diagonals, a resolution $\theta \in (0, 1)$ and a SNP $m^*$ most associated with the
primary trait, and when every SNP $i$ of $N^1_\theta(m^*)$ has some SNP outside
$N^2_\theta(i)$, it is $L_1(m^*)/2$ times a sum that involves only $z_i^2 - z_{m^*}^2$ and the
$w_j^2$.

## References

* [S. Chun, A. Casparino, N. A. Patsopoulos, D. C. Croteau-Chonka, B. A. Raby, P. L. De Jager,
  S. R. Sunyaev, C. Cotsapas, *Limited statistical evidence for shared genetic effects of eQTLs
  and autoimmune disease-associated loci in three major immune cell types* (Online Methods, Joint
  likelihood mapping (JLIM))][chun2017limited]
-/

public section

namespace Domains.Biology.StatisticalGenetics.JLIMStatistic

open Finset Domains.Biology.StatisticalGenetics.SingleCausalProfileLikelihood

variable {M : ℕ}

/-- The **LD neighbourhood** $N_\theta(i) = \{j \mid r_{ij}^2 > \theta\}$ of SNP $i$ at resolution
$\theta$, for an LD matrix $S$ with entries $r_{ij} = S_{ij}$.

Source: [S. Chun et al., *Limited statistical evidence for shared genetic effects of eQTLs and
autoimmune disease-associated loci in three major immune cell types* (Online Methods, Joint
likelihood mapping (JLIM))][chun2017limited]. -/
noncomputable def ldNeighbourhood (S : Matrix (Fin M) (Fin M) ℝ) (θ : ℝ) (i : Fin M) :
    Finset (Fin M) :=
  univ.filter fun j => θ < S i j ^ 2

/-- The **profile likelihood** $L(i)$ that SNP $i$ is the causal variant, for z-scores $Z$ and an
LD matrix $S$: the exponential of the single-causal-variant log-likelihood `causalLogLik` at the
non-centrality $\lambda = z_i$.

Source: [S. Chun et al., *Limited statistical evidence for shared genetic effects of eQTLs and
autoimmune disease-associated loci in three major immune cell types* (Online Methods, Joint
likelihood mapping (JLIM))][chun2017limited], where $L(i)$ is the profile likelihood, with
maximum-likelihood non-centrality $z_i$. -/
noncomputable def profileLik (S : Matrix (Fin M) (Fin M) ℝ) (Z : EuclideanSpace ℝ (Fin M))
    (i : Fin M) : ℝ :=
  Real.exp (causalLogLik S Z i (Z i))

/-- The **JLIM statistic** of joint likelihood mapping, for primary z-scores $Z$ with LD matrix
$S_1$, secondary z-scores $W$ with LD matrix $S_2$, a resolution $\theta$ and a SNP $m^*$:

$$\Lambda = \sum_{i \in N^1_\theta(m^*)} L_1(i) \left(\log L_2(i) - \max_{j \notin N^2_\theta(i)}
\log L_2(j)\right).$$

Here $L_1$ and $L_2$ are the profile likelihoods (`profileLik`) of $Z$ with $S_1$ and of $W$
with $S_2$; $\log L_2(i)$ enters as `causalLogLik` at the non-centrality $\lambda = w_i$.
$N^1_\theta$ and $N^2_\theta$ are the LD neighbourhoods (`ldNeighbourhood`) for $S_1$ and $S_2$.
The definition assumes that every SNP $i$ of $N^1_\theta(m^*)$ has some SNP outside
$N^2_\theta(i)$ (`hW`), so that every maximum is over a non-empty set.

Source: introduced here for any SNP $m^*$ and resolution $\theta$, for the statistic of
[S. Chun et al., *Limited statistical evidence for shared genetic effects of eQTLs and autoimmune
disease-associated loci in three major immune cell types* (Online Methods, Joint likelihood
mapping (JLIM))][chun2017limited], which defines it at the SNP $m^*$ most associated with the
primary trait, with $\theta = 0.8$ in its study. -/
noncomputable def jlimStatistic (S₁ S₂ : Matrix (Fin M) (Fin M) ℝ) (θ : ℝ)
    (Z W : EuclideanSpace ℝ (Fin M)) (m : Fin M)
    (hW : ∀ i ∈ ldNeighbourhood S₁ θ m, (ldNeighbourhood S₂ θ i)ᶜ.Nonempty) : ℝ :=
  ∑ i ∈ (ldNeighbourhood S₁ θ m).attach, profileLik S₁ Z i *
    (causalLogLik S₂ W i (W i) -
      (ldNeighbourhood S₂ θ i)ᶜ.sup' (hW i i.2) fun j => causalLogLik S₂ W j (W j))

-- Membership in `ldNeighbourhood`, unfolded.
theorem mem_ldNeighbourhood {S : Matrix (Fin M) (Fin M) ℝ} {θ : ℝ} {i j : Fin M} :
    j ∈ ldNeighbourhood S θ i ↔ θ < S i j ^ 2 := by
  rw [ldNeighbourhood, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ j, h⟩⟩

-- `profileLik` unfolded.
theorem profileLik_def (S : Matrix (Fin M) (Fin M) ℝ) (Z : EuclideanSpace ℝ (Fin M)) (i : Fin M) :
    profileLik S Z i = Real.exp (causalLogLik S Z i (Z i)) := by
  rw [profileLik]

-- `jlimStatistic` unfolded.
theorem jlimStatistic_def (S₁ S₂ : Matrix (Fin M) (Fin M) ℝ) (θ : ℝ)
    (Z W : EuclideanSpace ℝ (Fin M)) (m : Fin M)
    (hW : ∀ i ∈ ldNeighbourhood S₁ θ m, (ldNeighbourhood S₂ θ i)ᶜ.Nonempty) :
    jlimStatistic S₁ S₂ θ Z W m hW =
      ∑ i ∈ (ldNeighbourhood S₁ θ m).attach, profileLik S₁ Z i *
        (causalLogLik S₂ W i (W i) -
          (ldNeighbourhood S₂ θ i)ᶜ.sup' (hW i i.2) fun j => causalLogLik S₂ W j (W j)) := by
  rw [jlimStatistic]

-- The primary profile likelihood at `i` is that at `m` times `exp ((z_i² - z_m²) / 2)`.
private theorem profileLik_eq_mul_exp {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosDef)
    (hd : ∀ i, S i i = 1) (Z : EuclideanSpace ℝ (Fin M)) (i m : Fin M) :
    profileLik S Z i = profileLik S Z m * Real.exp ((Z i ^ 2 - Z m ^ 2) / 2) := by
  have h := (causalLogLik_profile S hS hd Z m).2.2 i m
  rw [profileLik, profileLik, ← Real.exp_add]
  congr 1
  linarith

-- The secondary log-likelihood ratio against the best fit outside a set is half the gap of the
-- squared z-scores.
private theorem logLik_sub_sup' {S : Matrix (Fin M) (Fin M) ℝ} (hS : S.PosDef)
    (hd : ∀ i, S i i = 1) (W : EuclideanSpace ℝ (Fin M)) (i : Fin M) (s : Finset (Fin M))
    (hs : s.Nonempty) :
    causalLogLik S W i (W i) - s.sup' hs (fun j => causalLogLik S W j (W j)) =
      (W i ^ 2 - s.sup' hs fun j => W j ^ 2) / 2 := by
  have hj : ∀ j, causalLogLik S W j (W j) =
      causalLogLik S W i (W i) + (W j ^ 2 - W i ^ 2) / 2 := by
    intro j
    have := (causalLogLik_profile S hS hd W j).2.2 j i
    linarith
  have hg : Monotone fun x : ℝ => causalLogLik S W i (W i) + (x - W i ^ 2) / 2 :=
    fun x y h => by dsimp only; linarith
  have hsup : s.sup' hs (fun j => causalLogLik S W j (W j)) =
      causalLogLik S W i (W i) + ((s.sup' hs fun j => W j ^ 2) - W i ^ 2) / 2 :=
    ((Finset.apply_sup'_eq_sup'_comp hs
      (fun x : ℝ => causalLogLik S W i (W i) + (x - W i ^ 2) / 2)
      fun x y => hg.map_sup x y).trans (Finset.sup'_congr _ rfl fun j _ => (hj j).symm)).symm
  rw [hsup]
  ring

/-- **Closed form of the JLIM statistic.** Let $Z = (z_i)$ and $W = (w_i)$ be primary and
secondary z-scores at $M$ SNPs, $S_1$ and $S_2$ positive definite LD matrices with unit diagonals,
$\theta \in (0, 1)$ a resolution and $m^*$ a SNP most associated with the primary trait,
$|z_i| \le |z_{m^*}|$ for every SNP $i$, and let $N^k_\theta(i)$ be the set of SNPs $j$ with
$(S_k)_{ij}^2 > \theta$. If every SNP $i$ of $N^1_\theta(m^*)$ has some SNP outside
$N^2_\theta(i)$, then the JLIM statistic is

$$\Lambda = \frac{L_1(m^*)}{2} \sum_{i \in N^1_\theta(m^*)} e^{\frac12 (z_i^2 - z_{m^*}^2)}
\left(w_i^2 - \max_{j \notin N^2_\theta(i)} w_j^2\right),$$

where $L_1(m^*)$ is the profile likelihood of $Z$ with $S_1$ at $m^*$. The factor $L_1(m^*)/2$
does not depend on $i$ or $W$, but it depends on $Z$. The condition $0 < \theta < 1$ is kept from
the page and the condition $|z_i| \le |z_{m^*}|$ for every $i$ from the source; the proof here does
not use them.

Source: [S. Chun et al., *Limited statistical evidence for shared genetic effects of eQTLs and
autoimmune disease-associated loci in three major immune cell types* (Online Methods, Joint
likelihood mapping (JLIM))][chun2017limited]. The source defines the statistic at the SNP $m^*$
most associated with the primary trait, with a user-specified resolution $\theta$ (set to $0.8$ in
its study); the page takes $0 < \theta < 1$; the general form is derived here. The source writes
the sum without the factor $L_1(m^*)/2$; the factor is derived here. -/
theorem jlimStatistic_eq {S₁ S₂ : Matrix (Fin M) (Fin M) ℝ} (hS₁ : S₁.PosDef) (hS₂ : S₂.PosDef)
    (hd₁ : ∀ i, S₁ i i = 1) (hd₂ : ∀ i, S₂ i i = 1) (θ : ℝ) (_hθ : θ ∈ Set.Ioo 0 1)
    (Z W : EuclideanSpace ℝ (Fin M)) (m : Fin M) (_hm : ∀ i, |Z i| ≤ |Z m|)
    (hW : ∀ i ∈ ldNeighbourhood S₁ θ m, (ldNeighbourhood S₂ θ i)ᶜ.Nonempty) :
    jlimStatistic S₁ S₂ θ Z W m hW =
      profileLik S₁ Z m / 2 * ∑ i ∈ (ldNeighbourhood S₁ θ m).attach,
        Real.exp ((Z i ^ 2 - Z m ^ 2) / 2) *
          (W i ^ 2 - (ldNeighbourhood S₂ θ i)ᶜ.sup' (hW i i.2) fun j => W j ^ 2) := by
  rw [jlimStatistic, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [profileLik_eq_mul_exp hS₁ hd₁ Z i m, logLik_sub_sup' hS₂ hd₂ W i _ (hW i i.2)]
  ring

end Domains.Biology.StatisticalGenetics.JLIMStatistic
