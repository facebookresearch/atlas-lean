/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Generators

/-!
# Reducing cocycles on the representative point groups

This file collects the tools used to put the cocycle of an integral plane group with one of the
representative point groups of `MathlibExt.Geometry.Wallpaper.PointGroupClass` into normal form,
by conjugating with translations and with elements of `GL₂(ℤ)` normalizing the point group.

* `MathlibExt.Geometry.Wallpaper.IsIntegralGroup.exists_eq_cocycleGroup_of_pointGroup_eq`: an
  integral group with point group `Q` is the group of a cocycle on `Q`.
* `IsCocycle.mem_intLattice_mul` (private to this file): the matrices on which a cocycle takes
  values in `ℤ²` are closed under products, so it suffices to check generators.
* `MathlibExt.Geometry.Wallpaper.affConj_of_generators`: if a translation makes a cocycle agree
  with another one modulo `ℤ²` on generators `R` and `M` of the point group, the two groups are
  affinely conjugate.
* `MathlibExt.Geometry.Wallpaper.affConj_affOfInt`: conjugating by an element `M` of `GL₂(ℤ)`
  that normalizes the point group replaces the cocycle `t` by `A ↦ M (t (M⁻¹ A M))`.
* `MathlibExt.Geometry.Wallpaper.IsCocycle.sub_mem_intLattice_of_mul_eq`: for a reflection `M`
  and a rotation `R` with `R M = M R'`, a cocycle that is integral on `R` and `R'` satisfies
  `R (t M) - t M ∈ ℤ²`.
* `MathlibExt.Geometry.Wallpaper.GL2.exists_sub_r2` and its analogues: for each rotation `R` among
  the generators, a translation `s` with `v + s - R s = 0`.
-/

@[expose] public section

noncomputable section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

variable {P : Subgroup (GL (Fin 2) ℤ)} {t t' u : GL (Fin 2) ℤ → E 2}

/-! ### Cocycles that are integral on generators -/

/-- The matrices on which a cocycle is integral are closed under products. -/
private theorem IsCocycle.mem_intLattice_mul (hu : IsCocycle P u) {A B : GL (Fin 2) ℤ} (hA : A ∈ P)
    (hB : B ∈ P) (huA : u A ∈ intLattice) (huB : u B ∈ intLattice) :
    u (A * B) ∈ intLattice := by
  rw [← sub_sub_cancel (u A + intLinear A (u B)) (u (A * B))]
  exact sub_mem (add_mem huA (intLinear_mem_intLattice A huB)) (hu A hA B hB)

/-- **A cocycle integral at a matrix is integral at its powers.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$, whose matrices act on $\mathbb{R}^2$ by multiplication. A map
$u : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$ if
$u(A) + A\,u(B) - u(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. If $R \in P$ and
$u(R) \in \mathbb{Z}^2$, then $u(R^k) \in \mathbb{Z}^2$ for every natural number $k$. -/
theorem IsCocycle.mem_intLattice_pow (hu : IsCocycle P u) {R : GL (Fin 2) ℤ} (hR : R ∈ P)
    (huR : u R ∈ intLattice) : ∀ k : ℕ, u (R ^ k) ∈ intLattice
  | 0 => by
    rw [pow_zero]
    exact hu.apply_one_mem
  | k + 1 => by
    rw [pow_succ']
    exact hu.mem_intLattice_mul hR (P.pow_mem hR k) huR (hu.mem_intLattice_pow hR huR k)

/-- The difference of two cocycles is a cocycle. -/
private theorem IsCocycle.sub (ht : IsCocycle P t) (ht' : IsCocycle P t') :
    IsCocycle P fun A ↦ t A - t' A := by
  intro A hA B hB
  convert sub_mem (ht A hA B hB) (ht' A hA B hB) using 1
  simp only [map_sub]
  abel

/-- **A cocycle constraint from a relation $R M = M R'$.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$, whose matrices act on $\mathbb{R}^2$ by multiplication. A map
$u : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$ if
$u(A) + A\,u(B) - u(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. Let $R, M, R' \in P$ satisfy
$R M = M R'$. If $u(R) \in \mathbb{Z}^2$ and $u(R') \in \mathbb{Z}^2$, then
$R\,u(M) - u(M) \in \mathbb{Z}^2$. -/
theorem IsCocycle.sub_mem_intLattice_of_mul_eq (hu : IsCocycle P u) {R M R' : GL (Fin 2) ℤ}
    (hR : R ∈ P) (hM : M ∈ P) (hR' : R' ∈ P) (hrel : R * M = M * R')
    (huR : u R ∈ intLattice) (huR' : u R' ∈ intLattice) :
    intLinear R (u M) - u M ∈ intLattice := by
  have h1 := hu R hR M hM
  have h2 := hu M hM R' hR'
  rw [hrel] at h1
  have e : intLinear R (u M) - u M = (u R + intLinear R (u M) - u (M * R')) -
      (u M + intLinear M (u R') - u (M * R')) - u R + intLinear M (u R') := by
    abel
  rw [e]
  exact add_mem (sub_mem (sub_mem h1 h2) huR) (intLinear_mem_intLattice M huR')

/-- **A cocycle constraint at an involution.** Let $P$ be a subgroup of $\mathrm{GL}_2(\mathbb{Z})$,
whose matrices act on $\mathbb{R}^2$ by multiplication. A map
$u : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$ if
$u(A) + A\,u(B) - u(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. If $M \in P$ and $M^2 = 1$, then
$u(M) + M\,u(M) \in \mathbb{Z}^2$. -/
theorem IsCocycle.add_mem_intLattice_of_mul_self (hu : IsCocycle P u) {M : GL (Fin 2) ℤ}
    (hM : M ∈ P) (hMM : M * M = 1) : u M + intLinear M (u M) ∈ intLattice := by
  have h := hu M hM M hM
  rw [hMM] at h
  rw [← sub_add_cancel (u M + intLinear M (u M)) (u 1)]
  exact add_mem h hu.apply_one_mem

/-! ### Conjugating by a translation -/

/-- **Conjugating a cocycle group by a translation.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$, whose matrices act on $\mathbb{R}^2$ by multiplication. A map
$t : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$ if
$t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. For such a cocycle $t$, write
$\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of $\mathbb{R}^2$ with
$A \in P$ and $n \in \mathbb{Z}^2$. Call two groups $\Gamma_1$ and $\Gamma_2$ of invertible affine
maps of $\mathbb{R}^2$ affinely conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some
invertible affine map $\varphi$ of $\mathbb{R}^2$. For every cocycle $t$ on $P$ modulo
$\mathbb{Z}^2$ and every $s \in \mathbb{R}^2$, the map $t'(A) = t(A) + s - A s$ is again a cocycle
on $P$ modulo $\mathbb{Z}^2$, and $\Gamma(P, t)$ is affinely conjugate to $\Gamma(P, t')$. -/
theorem affConj_translate (ht : IsCocycle P t) (s : E 2) :
    AffConj (cocycleGroup P t ht)
      (cocycleGroup P (fun A ↦ t A + s - intLinear A s) (ht.translate s)) :=
  ⟨_, conjBy_constVAdd_cocycleGroup ht s⟩

/-- **Cocycle groups that agree on generators up to a translation are conjugate.** Let $P$ be a
subgroup of $\mathrm{GL}_2(\mathbb{Z})$, whose matrices act on $\mathbb{R}^2$ by multiplication. A
map $t : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$ if
$t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. For such a cocycle $t$, write
$\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of $\mathbb{R}^2$ with
$A \in P$ and $n \in \mathbb{Z}^2$. Call two groups $\Gamma_1$ and $\Gamma_2$ of invertible affine
maps of $\mathbb{R}^2$ affinely conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some
invertible affine map $\varphi$ of $\mathbb{R}^2$. Let $t$ and $t'$ be cocycles on $P$ modulo
$\mathbb{Z}^2$, and let $R, M \in P$ be such that every element of $P$ is $R^k$ or $R^k M$ for some
natural number $k$. If some $s \in \mathbb{R}^2$ satisfies $t(R) + s - R s - t'(R) \in \mathbb{Z}^2$
and $t(M) + s - M s - t'(M) \in \mathbb{Z}^2$, then $\Gamma(P, t)$ is affinely conjugate to
$\Gamma(P, t')$. -/
theorem affConj_of_generators (ht : IsCocycle P t) (ht' : IsCocycle P t')
    {R M : GL (Fin 2) ℤ} (hR : R ∈ P) (hM : M ∈ P)
    (hgen : ∀ A ∈ P, ∃ k : ℕ, A = R ^ k ∨ A = R ^ k * M) (s : E 2)
    (hsR : t R + s - intLinear R s - t' R ∈ intLattice)
    (hsM : t M + s - intLinear M s - t' M ∈ intLattice) :
    AffConj (cocycleGroup P t ht) (cocycleGroup P t' ht') := by
  refine ⟨AffineEquiv.constVAdd ℝ (E 2) s, ?_⟩
  rw [conjBy_constVAdd_cocycleGroup]
  refine cocycleGroup_congr _ _ fun A hA ↦ ?_
  have hd : IsCocycle P fun A ↦ t A + s - intLinear A s - t' A := (ht.translate s).sub ht'
  obtain ⟨k, rfl | rfl⟩ := hgen A hA
  · exact hd.mem_intLattice_pow hR hsR k
  · exact hd.mem_intLattice_mul (P.pow_mem hR k) hM (hd.mem_intLattice_pow hR hsR k) hsM

/-- Changing the point group along an equality, and the cocycle by integer vectors, does not
change the group. -/
private theorem cocycleGroup_congr_of_eq {P' : Subgroup (GL (Fin 2) ℤ)} (ht : IsCocycle P t)
    (ht' : IsCocycle P' t') (hP : P = P') (h : ∀ A ∈ P', t A - t' A ∈ intLattice) :
    cocycleGroup P t ht = cocycleGroup P' t' ht' := by
  subst hP
  exact cocycleGroup_congr ht ht' h

/-- **Conjugating a cocycle group by a normalizing integer matrix.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$, whose matrices act on $\mathbb{R}^2$ by multiplication. A map
$t : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$ if
$t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. For such a cocycle $t$, write
$\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of $\mathbb{R}^2$ with
$A \in P$ and $n \in \mathbb{Z}^2$. Call two groups $\Gamma_1$ and $\Gamma_2$ of invertible affine
maps of $\mathbb{R}^2$ affinely conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some
invertible affine map $\varphi$ of $\mathbb{R}^2$. Let $t$ be a cocycle on $P$ modulo $\mathbb{Z}^2$
and let $M \in \mathrm{GL}_2(\mathbb{Z})$ normalize $P$: $\{M A M^{-1} : A \in P\} = P$. Then
$t'(A) = M\,t(M^{-1} A M)$ is again a cocycle on $P$ modulo $\mathbb{Z}^2$, and $\Gamma(P, t)$ is
affinely conjugate to $\Gamma(P, t')$. -/
theorem affConj_affOfInt (ht : IsCocycle P t) (M : GL (Fin 2) ℤ)
    (hM : P.map (MulAut.conj M).toMonoidHom = P) :
    AffConj (cocycleGroup P t ht)
      (cocycleGroup P (fun A ↦ intLinear M (t (M⁻¹ * A * M))) (hM ▸ ht.conj M)) :=
  ⟨affOfInt M 0, (conjBy_affOfInt_cocycleGroup ht M).trans
    (cocycleGroup_congr_of_eq _ _ hM fun A _ ↦ by rw [sub_self]; exact zero_mem _)⟩

/-- **Integral models without glide are split.** Each of the 17 wallpaper types $w$ comes with a
representative point group $P_w \subseteq \mathrm{GL}_2(\mathbb{Z})$ and a glide pair
$(a, b) \in \mathbb{Z}^2$, which is $(1, 0)$ for pg and pmg, $(1, 1)$ for pgg and p4g, and $(0, 0)$
for the other thirteen types. The integral model of $w$ is the group of the affine maps
$x \mapsto A x + t_w(A) + n$ of $\mathbb{R}^2$ with $A \in P_w$ and $n \in \mathbb{Z}^2$, where
$t_w(A) = (a/2, b/2)$ if $\det A = -1$ and $t_w(A) = 0$ otherwise. If the glide pair of $w$ is
$(0, 0)$, its integral model is the group of the maps $x \mapsto A x + n$ with $A \in P_w$ and
$n \in \mathbb{Z}^2$. -/
theorem WallpaperType.intModel_eq_of_glide_eq {w : WallpaperType} (hw : w.glide = (0, 0)) :
    w.intModel = cocycleGroup w.pointGroupClass.subgroup 0 isCocycle_zero := by
  refine cocycleGroup_congr _ _ fun A _ ↦ ?_
  simp only [WallpaperType.cocycle, hw, halfVec_zero, glideCocycle, ite_self, Pi.zero_apply,
    sub_zero]
  exact zero_mem _

/-- **An integral plane group is the group of a cocycle on its point group.** Let $\Gamma$ be an
integral plane group: a group of invertible affine maps of $\mathbb{R}^2$ in which every element has
the form $x \mapsto A x + b$ with $A \in \mathrm{GL}_2(\mathbb{Z})$ and $b \in \mathbb{R}^2$, which
contains the translation $x \mapsto x + v$ exactly when $v \in \mathbb{Z}^2$, and whose point group,
the set of the matrices $A \in \mathrm{GL}_2(\mathbb{Z})$ occurring as linear parts of its elements,
is finite. Let $Q$ be the point group of $\Gamma$. Then there is a map
$t : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ with $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for
all $A, B \in Q$ such that $\Gamma$ is the group of the affine maps $x \mapsto A x + t(A) + n$ with
$A \in Q$ and $n \in \mathbb{Z}^2$. -/
theorem IsIntegralGroup.exists_eq_cocycleGroup_of_pointGroup_eq {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) {Q : Subgroup (GL (Fin 2) ℤ)} (hP : pointGroup Γ = Q) :
    ∃ t : GL (Fin 2) ℤ → E 2, ∃ ht : IsCocycle Q t, Γ = cocycleGroup Q t ht := by
  obtain ⟨t, ht, hΓt⟩ := hΓ.exists_eq_cocycleGroup
  revert ht hΓt
  rw [hP]
  exact fun ht hΓt ↦ ⟨t, ht, hΓt⟩

/-- **Reducing to cocycles that are integral at one matrix.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$, whose matrices act on $\mathbb{R}^2$ by multiplication. A map
$t : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$ if
$t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. For such a cocycle $t$, write
$\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of $\mathbb{R}^2$ with
$A \in P$ and $n \in \mathbb{Z}^2$. Call two groups $\Gamma_1$ and $\Gamma_2$ of invertible affine
maps of $\mathbb{R}^2$ affinely conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some
invertible affine map $\varphi$ of $\mathbb{R}^2$. Let $t$ be a cocycle on $P$ modulo
$\mathbb{Z}^2$, let $\Gamma'$ be a group of invertible affine maps of $\mathbb{R}^2$, and let
$R \in \mathrm{GL}_2(\mathbb{Z})$ be such that for every $v \in \mathbb{R}^2$ some
$s \in \mathbb{R}^2$ satisfies $v + s - R s = 0$. If $\Gamma(P, u)$ is affinely conjugate to
$\Gamma'$ for every cocycle $u$ on $P$ modulo $\mathbb{Z}^2$ with $u(R) \in \mathbb{Z}^2$, then
$\Gamma(P, t)$ is affinely conjugate to $\Gamma'$. -/
theorem affConj_of_rotation (ht : IsCocycle P t) {R : GL (Fin 2) ℤ}
    (hfix : ∀ v : E 2, ∃ s : E 2, v + s - intLinear R s = 0) {Γ' : Subgroup (AffineGroup 2)}
    (h : ∀ u (hu : IsCocycle P u), u R ∈ intLattice → AffConj (cocycleGroup P u hu) Γ') :
    AffConj (cocycleGroup P t ht) Γ' := by
  obtain ⟨s, hs⟩ := hfix (t R)
  refine (affConj_translate ht s).trans (h _ _ ?_)
  rw [hs]
  exact zero_mem _

/-! ### Translations fixing a rotation part -/

namespace GL2

/-- **Solving $v + s - R s = 0$ for the half-turn.** Let $R = -1 \in \mathrm{GL}_2(\mathbb{Z})$,
acting on $\mathbb{R}^2$ by multiplication. For every $v \in \mathbb{R}^2$ there is
$s \in \mathbb{R}^2$ with $v + s - R s = 0$. -/
theorem exists_sub_r2 (v : E 2) : ∃ s : E 2, v + s - intLinear r2 s = 0 :=
  ⟨WithLp.toLp 2 ![-v 0 / 2, -v 1 / 2], by ext i; fin_cases i <;> simp [Fin.sum_univ_two] <;> ring⟩

/-- **Solving $v + s - R s = 0$ for an integer matrix of order 3.** Let
$R = \begin{pmatrix} 0 & -1 \\ 1 & -1 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})$, acting on
$\mathbb{R}^2$ by multiplication. For every $v \in \mathbb{R}^2$ there is $s \in \mathbb{R}^2$ with
$v + s - R s = 0$. -/
theorem exists_sub_r3 (v : E 2) : ∃ s : E 2, v + s - intLinear r3 s = 0 :=
  ⟨WithLp.toLp 2 ![-(2 * v 0 - v 1) / 3, -(v 0 + v 1) / 3], by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two] <;> ring⟩

/-- **Solving $v + s - R s = 0$ for an integer matrix of order 4.** Let
$R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})$, acting on
$\mathbb{R}^2$ by multiplication. For every $v \in \mathbb{R}^2$ there is $s \in \mathbb{R}^2$ with
$v + s - R s = 0$. -/
theorem exists_sub_r4 (v : E 2) : ∃ s : E 2, v + s - intLinear r4 s = 0 :=
  ⟨WithLp.toLp 2 ![-(v 0 - v 1) / 2, -(v 0 + v 1) / 2], by
    ext i; fin_cases i <;> simp [Fin.sum_univ_two] <;> ring⟩

/-- **Solving $v + s - R s = 0$ for an integer matrix of order 6.** Let
$R = \begin{pmatrix} 1 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{GL}_2(\mathbb{Z})$, acting on
$\mathbb{R}^2$ by multiplication. For every $v \in \mathbb{R}^2$ there is $s \in \mathbb{R}^2$ with
$v + s - R s = 0$. -/
theorem exists_sub_r6 (v : E 2) : ∃ s : E 2, v + s - intLinear r6 s = 0 :=
  ⟨WithLp.toLp 2 ![v 1 - v 0, -v 0], by ext i; fin_cases i <;> simp [Fin.sum_univ_two]⟩

end GL2

/-- **A representative point group listed by powers of one matrix is cyclic.** Let $P$ be one of the
thirteen representative point groups in $\mathrm{GL}_2(\mathbb{Z})$, each given by an explicit list
of integer matrices. Let $R \in \mathrm{GL}_2(\mathbb{Z})$ and let $n$ be a natural number. If every
matrix of the list of $P$ equals $R^k$ for some $k < n$, then every element of $P$ equals $R^k$ for
some natural number $k$. -/
theorem exists_eq_pow_of_forall_mem_elements {c : PointGroupClass} {R : GL (Fin 2) ℤ} (n : ℕ)
    (h : ∀ a ∈ c.elements, ∃ k < n, a = (R : Matrix (Fin 2) (Fin 2) ℤ) ^ k) :
    ∀ A ∈ c.subgroup, ∃ k : ℕ, A = R ^ k := by
  intro A hA
  obtain ⟨k, -, hk⟩ := h _ (PointGroupClass.mem_subgroup.1 hA)
  exact ⟨k, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hk)⟩

/-- **A representative point group listed by $R^k$ and $R^k M$ consists of these products.** Let $P$
be one of the thirteen representative point groups in $\mathrm{GL}_2(\mathbb{Z})$, each given by an
explicit list of integer matrices. Let $R, M \in \mathrm{GL}_2(\mathbb{Z})$ and let $n$ be a natural
number. If every matrix of the list of $P$ equals $R^k$ or $R^k M$ for some $k < n$, then every
element of $P$ equals $R^k$ or $R^k M$ for some natural number $k$. -/
theorem exists_eq_pow_or_of_forall_mem_elements {c : PointGroupClass} {R M : GL (Fin 2) ℤ}
    (n : ℕ) (h : ∀ a ∈ c.elements, ∃ k < n, a = (R : Matrix (Fin 2) (Fin 2) ℤ) ^ k ∨
      a = (R : Matrix (Fin 2) (Fin 2) ℤ) ^ k * (M : Matrix (Fin 2) (Fin 2) ℤ)) :
    ∀ A ∈ c.subgroup, ∃ k : ℕ, A = R ^ k ∨ A = R ^ k * M := by
  intro A hA
  obtain ⟨k, -, hk⟩ := h _ (PointGroupClass.mem_subgroup.1 hA)
  refine ⟨k, hk.imp (fun hk ↦ Units.ext ?_) (fun hk ↦ Units.ext ?_)⟩
  · rw [Units.val_pow_eq_pow_val]
    exact hk
  · rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact hk

/-- **A cocycle group over a cyclic group is split when $s \mapsto s - R s$ is onto.** Let $P$ be a
subgroup of $\mathrm{GL}_2(\mathbb{Z})$, whose matrices act on $\mathbb{R}^2$ by multiplication. A
map $t : \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$ if
$t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. For such a cocycle $t$, write
$\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of $\mathbb{R}^2$ with
$A \in P$ and $n \in \mathbb{Z}^2$. Call two groups $\Gamma_1$ and $\Gamma_2$ of invertible affine
maps of $\mathbb{R}^2$ affinely conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some
invertible affine map $\varphi$ of $\mathbb{R}^2$. Let $t$ be a cocycle on $P$ modulo
$\mathbb{Z}^2$, and let $R \in P$ be such that every element of $P$ is $R^k$ for some natural number
$k$ and for every $v \in \mathbb{R}^2$ some $s \in \mathbb{R}^2$ satisfies $v + s - R s = 0$. Then
$\Gamma(P, t)$ is affinely conjugate to the group of the maps $x \mapsto A x + n$ with $A \in P$ and
$n \in \mathbb{Z}^2$. -/
theorem affConj_zero_of_cyclic (ht : IsCocycle P t) {R : GL (Fin 2) ℤ} (hR : R ∈ P)
    (hgen : ∀ A ∈ P, ∃ k : ℕ, A = R ^ k)
    (hfix : ∀ v : E 2, ∃ s : E 2, v + s - intLinear R s = 0) :
    AffConj (cocycleGroup P t ht) (cocycleGroup P 0 isCocycle_zero) := by
  obtain ⟨s, hs⟩ := hfix (t R)
  have hsR : t R + s - intLinear R s - (0 : GL (Fin 2) ℤ → E 2) R ∈ intLattice := by
    rw [Pi.zero_apply, sub_zero, hs]
    exact zero_mem _
  exact affConj_of_generators ht isCocycle_zero hR hR
    (fun A hA ↦ (hgen A hA).imp fun _ h ↦ Or.inl h) s hsR hsR

end MathlibExt.Geometry.Wallpaper
