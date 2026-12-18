/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.Crystallographic.Wallpaper.Basic

/-!
# Integral plane groups

After an affine change of coordinates, the translations of a plane crystallographic group are
exactly the integer vectors `ℤ²` and its linear parts are integer matrices. This file sets up
that integral model.

* `MathlibExt.Geometry.Wallpaper.intLattice`: the integer points `ℤ²` of `E 2`.
* `MathlibExt.Geometry.Wallpaper.intLinear A`: the linear automorphism of `E 2` with matrix
  `A ∈ GL₂(ℤ)` in the standard basis; `MathlibExt.Geometry.Wallpaper.affOfInt A t` is the affine
  map `x ↦ A x + t`.
* `MathlibExt.Geometry.Wallpaper.conjBy`, `MathlibExt.Geometry.Wallpaper.AffConj`: conjugation of
  groups of affine maps, and conjugacy by an affine automorphism.
  `MathlibExt.Geometry.Wallpaper.affinelyEquivalent_iff_affConj` relates it to
  `AffinelyEquivalent`.
* `MathlibExt.Geometry.Wallpaper.IsIntegralGroup Γ`: the translations of `Γ` are exactly `ℤ²`,
  its linear parts are integer matrices, and its point group
  `MathlibExt.Geometry.Wallpaper.pointGroup Γ ≤ GL₂(ℤ)` is finite.
* `MathlibExt.Geometry.Wallpaper.cocycleGroup P t`: for a subgroup `P ≤ GL₂(ℤ)` and a map
  `t : GL₂(ℤ) → E 2` that is a cocycle modulo `ℤ²` on `P`, the group of maps `x ↦ A x + t A + n`
  with `A ∈ P` and `n ∈ ℤ²`. Every integral group has this form
  (`MathlibExt.Geometry.Wallpaper.IsIntegralGroup.exists_eq_cocycleGroup`), and conjugating by a
  translation or by an element of `GL₂(ℤ)` changes the cocycle by an explicit formula.
-/

@[expose] public section

noncomputable section

open MathlibExt.Geometry.CrystallographicShared

namespace MathlibExt.Geometry.Wallpaper

/-! ### Conjugacy of groups of affine maps -/

section Conj

variable {d : ℕ}

-- `conjBy φ Γ` is the pointwise action `MulAut.conj φ • Γ` (`conjBy_eq_smul`); the name
-- avoids opening the `Pointwise` scope throughout the classification.
/-- **Conjugate of a group of affine maps.** For a natural number $d$, an invertible affine map
$\varphi$ of $\mathbb{R}^d$ and a group $\Gamma$ of invertible affine maps of $\mathbb{R}^d$, the
conjugate group $\varphi \Gamma \varphi^{-1} = \{\varphi g \varphi^{-1} : g \in \Gamma\}$. -/
def conjBy (φ : AffineGroup d) (Γ : Subgroup (AffineGroup d)) : Subgroup (AffineGroup d) :=
  Γ.map (MulAut.conj φ).toMonoidHom

/-- **Membership in a conjugate group.** Let $d$ be a natural number, $\varphi$ and $g$ invertible
affine maps of $\mathbb{R}^d$ and $\Gamma$ a group of invertible affine maps of $\mathbb{R}^d$. Then
$g \in \varphi \Gamma \varphi^{-1}$ if and only if $\varphi^{-1} g \varphi \in \Gamma$, where
$\varphi \Gamma \varphi^{-1} = \{\varphi h \varphi^{-1} : h \in \Gamma\}$. -/
theorem mem_conjBy {φ : AffineGroup d} {Γ : Subgroup (AffineGroup d)} {g : AffineGroup d} :
    g ∈ conjBy φ Γ ↔ φ⁻¹ * g * φ ∈ Γ := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    simpa [mul_assoc] using hh
  · intro hg
    exact ⟨φ⁻¹ * g * φ, hg, by simp [mul_assoc]⟩

open scoped Pointwise in
/-- **A conjugate group is an image under an inner automorphism.** Let $d$ be a natural number,
$\varphi$ an invertible affine map of $\mathbb{R}^d$ and $\Gamma$ a group of invertible affine maps
of $\mathbb{R}^d$. The conjugate group
$\varphi \Gamma \varphi^{-1} = \{\varphi g \varphi^{-1} : g \in \Gamma\}$ is the image of $\Gamma$
under the inner automorphism $h \mapsto \varphi h \varphi^{-1}$ of the group of invertible affine
maps, acting on subgroups pointwise. -/
theorem conjBy_eq_smul (φ : AffineGroup d) (Γ : Subgroup (AffineGroup d)) :
    conjBy φ Γ = MulAut.conj φ • Γ := by
  ext g
  rw [mem_conjBy, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def,
    MulAut.conj_inv_apply]

/-- **Conjugating by the identity.** Let $d$ be a natural number and $\Gamma$ a group of invertible
affine maps of $\mathbb{R}^d$. Conjugating $\Gamma$ by the identity map gives $\Gamma$:
$\{1 \cdot g \cdot 1^{-1} : g \in \Gamma\} = \Gamma$. -/
theorem conjBy_one (Γ : Subgroup (AffineGroup d)) : conjBy 1 Γ = Γ := by
  ext g
  simp [mem_conjBy]

/-- **Conjugating by a product.** Let $d$ be a natural number, $\varphi$, $\psi$ invertible affine
maps of $\mathbb{R}^d$ and $\Gamma$ a group of invertible affine maps of $\mathbb{R}^d$. Then
$(\varphi \psi) \Gamma (\varphi \psi)^{-1} = \varphi (\psi \Gamma \psi^{-1}) \varphi^{-1}$, where
$\varphi \Gamma \varphi^{-1} = \{\varphi g \varphi^{-1} : g \in \Gamma\}$. -/
theorem conjBy_mul (φ ψ : AffineGroup d) (Γ : Subgroup (AffineGroup d)) :
    conjBy (φ * ψ) Γ = conjBy φ (conjBy ψ Γ) := by
  ext g
  simp [mem_conjBy, mul_assoc]

/-- **Affinely conjugate groups of affine maps.** For a natural number $d$, two groups $\Gamma_1$,
$\Gamma_2$ of invertible affine maps of $\mathbb{R}^d$ are affinely conjugate if
$\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some invertible affine map $\varphi$ of
$\mathbb{R}^d$, where $\varphi \Gamma \varphi^{-1} = \{\varphi g \varphi^{-1} : g \in \Gamma\}$. -/
def AffConj (Γ₁ Γ₂ : Subgroup (AffineGroup d)) : Prop :=
  ∃ φ : AffineGroup d, conjBy φ Γ₁ = Γ₂

/-- **Affine conjugacy is reflexive.** For a natural number $d$, every group of invertible affine
maps of $\mathbb{R}^d$ is affinely conjugate to itself.

Groups $\Gamma_1$, $\Gamma_2$ of invertible affine maps of $\mathbb{R}^d$ are called affinely
conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some invertible affine map $\varphi$ of
$\mathbb{R}^d$, where $\varphi \Gamma \varphi^{-1} = \{\varphi g \varphi^{-1} : g \in \Gamma\}$. -/
theorem AffConj.refl (Γ : Subgroup (AffineGroup d)) : AffConj Γ Γ :=
  ⟨1, conjBy_one Γ⟩

/-- **Affine conjugacy is symmetric.** Let $d$ be a natural number and $\Gamma_1$, $\Gamma_2$ groups
of invertible affine maps of $\mathbb{R}^d$. If $\Gamma_1$ is affinely conjugate to $\Gamma_2$, then
$\Gamma_2$ is affinely conjugate to $\Gamma_1$.

Groups $\Gamma_1$, $\Gamma_2$ of invertible affine maps of $\mathbb{R}^d$ are called affinely
conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some invertible affine map $\varphi$ of
$\mathbb{R}^d$, where $\varphi \Gamma \varphi^{-1} = \{\varphi g \varphi^{-1} : g \in \Gamma\}$. -/
theorem AffConj.symm {Γ₁ Γ₂ : Subgroup (AffineGroup d)} (h : AffConj Γ₁ Γ₂) : AffConj Γ₂ Γ₁ := by
  obtain ⟨φ, rfl⟩ := h
  exact ⟨φ⁻¹, by rw [← conjBy_mul, inv_mul_cancel, conjBy_one]⟩

/-- **Affine conjugacy is transitive.** Let $d$ be a natural number and $\Gamma_1$, $\Gamma_2$,
$\Gamma_3$ groups of invertible affine maps of $\mathbb{R}^d$. If $\Gamma_1$ is affinely conjugate
to $\Gamma_2$ and $\Gamma_2$ to $\Gamma_3$, then $\Gamma_1$ is affinely conjugate to $\Gamma_3$.

Groups $\Gamma_1$, $\Gamma_2$ of invertible affine maps of $\mathbb{R}^d$ are called affinely
conjugate if $\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some invertible affine map $\varphi$ of
$\mathbb{R}^d$, where $\varphi \Gamma \varphi^{-1} = \{\varphi g \varphi^{-1} : g \in \Gamma\}$. -/
theorem AffConj.trans {Γ₁ Γ₂ Γ₃ : Subgroup (AffineGroup d)} (h₁₂ : AffConj Γ₁ Γ₂)
    (h₂₃ : AffConj Γ₂ Γ₃) : AffConj Γ₁ Γ₃ := by
  obtain ⟨φ, rfl⟩ := h₁₂
  obtain ⟨ψ, rfl⟩ := h₂₃
  exact ⟨ψ * φ, conjBy_mul ψ φ Γ₁⟩

/-- **Conjugating a translation by an affine map.** Let $k$ be a ring, $V$ a $k$-module and $P$ an
affine space over $V$. Let $g$ be an invertible affine map of $P$ with linear part $\vec{g}$, let
$v \in V$, and let $\tau_v \colon p \mapsto v + p$ be the translation by $v$. Then
$g \tau_v g^{-1} = \tau_{\vec{g}(v)}$. -/
theorem _root_.AffineEquiv.mul_constVAdd_mul_inv {k V P : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] (g : P ≃ᵃ[k] P) (v : V) :
    g * AffineEquiv.constVAdd k P v * g⁻¹ = AffineEquiv.constVAdd k P (g.linear v) := by
  refine AffineEquiv.ext fun x ↦ ?_
  change g (v +ᵥ g.symm x) = g.linear v +ᵥ x
  rw [g.map_vadd, g.apply_symm_apply]

/-- **Conjugating a translation by the inverse of an affine map.** Let $k$ be a ring, $V$ a
$k$-module and $P$ an affine space over $V$. Let $g$ be an invertible affine map of $P$ with linear
part $\vec{g}$, let $v \in V$, and let $\tau_v \colon p \mapsto v + p$ be the translation by $v$.
Then $g^{-1} \tau_v g = \tau_{\vec{g}^{-1}(v)}$. -/
theorem _root_.AffineEquiv.inv_mul_constVAdd_mul {k V P : Type*} [Ring k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] (g : P ≃ᵃ[k] P) (v : V) :
    g⁻¹ * AffineEquiv.constVAdd k P v * g = AffineEquiv.constVAdd k P (g.linear.symm v) := by
  have h := AffineEquiv.mul_constVAdd_mul_inv g⁻¹ v
  rw [inv_inv] at h
  rw [h, AffineEquiv.inv_def, AffineEquiv.linear_symm]

/-- **Affine equivalence is affine conjugacy of the affine maps.** Let $d$ be a natural number and
$G_1$, $G_2$ groups of isometries of $\mathbb{R}^d$. Then $G_1$ and $G_2$ are affinely equivalent if
and only if the groups of their elements viewed as affine maps are affinely conjugate.

Groups $G_1$, $G_2$ of isometries of $\mathbb{R}^d$ are called affinely equivalent if some
invertible affine map $\varphi$ of $\mathbb{R}^d$ satisfies
$\{\varphi g \varphi^{-1} : g \in G_1\} = \{g : g \in G_2\}$ as sets of affine maps. Groups
$\Gamma_1$, $\Gamma_2$ of invertible affine maps of $\mathbb{R}^d$ are called affinely conjugate if
$\varphi \Gamma_1 \varphi^{-1} = \Gamma_2$ for some invertible affine map $\varphi$ of
$\mathbb{R}^d$, where $\varphi \Gamma \varphi^{-1} = \{\varphi g \varphi^{-1} : g \in \Gamma\}$. An
isometry of $\mathbb{R}^d$ is here an affine bijection of $\mathbb{R}^d$ onto itself that preserves
the Euclidean distance. -/
theorem affinelyEquivalent_iff_affConj {G₁ G₂ : Subgroup (EuclideanIsom d)} :
    AffinelyEquivalent G₁ G₂ ↔ AffConj (toAff G₁) (toAff G₂) := by
  rw [affinelyEquivalent_iff_image_eq]
  refine exists_congr fun φ ↦ ?_
  refine Iff.trans ?_ SetLike.coe_set_eq
  rw [conjBy, Subgroup.coe_map]
  rfl

end Conj

/-! ### The integer lattice and integer matrices -/

/-- **The integer lattice of the plane.** The additive subgroup $\mathbb{Z}^2$ of the Euclidean
plane $\mathbb{R}^2$ formed by the points whose two coordinates are integers. -/
def intLattice : AddSubgroup (E 2) where
  carrier := {v | ∀ i, ∃ n : ℤ, v i = n}
  add_mem' := by
    intro v w hv hw i
    obtain ⟨m, hm⟩ := hv i
    obtain ⟨n, hn⟩ := hw i
    exact ⟨m + n, by simp [hm, hn]⟩
  zero_mem' := fun _ ↦ ⟨0, by simp⟩
  neg_mem' := by
    intro v hv i
    obtain ⟨m, hm⟩ := hv i
    exact ⟨-m, by simp [hm]⟩

/-- Membership in `ℤ²`, coordinatewise. -/
private theorem mem_intLattice {v : E 2} : v ∈ intLattice ↔ ∀ i, ∃ n : ℤ, v i = n :=
  Iff.rfl

/-- **Points with integer coordinates.** If the coordinates of a point $v$ of $\mathbb{R}^2$ are
integers $m$ and $n$, then $v \in \mathbb{Z}^2$.

Here $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$ with integer coordinates. -/
theorem mem_intLattice_of_eq {v : E 2} {m n : ℤ} (h0 : v 0 = m) (h1 : v 1 = n) :
    v ∈ intLattice := by
  intro i
  fin_cases i
  · exact ⟨m, h0⟩
  · exact ⟨n, h1⟩

/-- **The standard basis vectors are integer points.** Each of the standard basis vectors $(1, 0)$
and $(0, 1)$ of $\mathbb{R}^2$ lies in $\mathbb{Z}^2$.

Here $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$ with integer coordinates. -/
theorem single_mem_intLattice (i : Fin 2) : EuclideanSpace.single i (1 : ℝ) ∈ intLattice := by
  refine mem_intLattice.2 fun j ↦ ?_
  by_cases h : j = i
  · exact ⟨1, by simp [h]⟩
  · exact ⟨0, by simp [h]⟩

/-- **The linear map of an integer matrix.** For a $2 \times 2$ integer matrix $A$, the real-linear
map $x \mapsto A x$ of the Euclidean plane $\mathbb{R}^2$, with $A$ acting on coordinates in the
standard basis. -/
def intLin (A : Matrix (Fin 2) (Fin 2) ℤ) : E 2 →ₗ[ℝ] E 2 :=
  Matrix.toEuclideanLin (A.map (Int.castRingHom ℝ))

/-- **Coordinates of the image under an integer matrix.** For a $2 \times 2$ integer matrix
$A = (a_{ij})$, a point $x = (x_1, x_2)$ of $\mathbb{R}^2$ and $i \in \{1, 2\}$, the $i$-th
coordinate of $A x$ is $a_{i1} x_1 + a_{i2} x_2$, where $A$ acts on $\mathbb{R}^2$ in the standard
basis. -/
@[simp]
theorem intLin_apply (A : Matrix (Fin 2) (Fin 2) ℤ) (x : E 2) (i : Fin 2) :
    intLin A x i = ∑ j, (A i j : ℝ) * x j :=
  rfl

/-- **The linear map of a product of integer matrices.** For $2 \times 2$ integer matrices $A$ and
$B$, the linear map $x \mapsto (A B) x$ of $\mathbb{R}^2$ is the composite of $x \mapsto B x$
followed by $x \mapsto A x$, where matrices act on $\mathbb{R}^2$ in the standard basis. -/
theorem intLin_mul (A B : Matrix (Fin 2) (Fin 2) ℤ) : intLin (A * B) = intLin A ∘ₗ intLin B := by
  rw [intLin, Matrix.map_mul]
  exact Matrix.toLpLin_mul_same 2 _ _

/-- **The identity matrix gives the identity map.** The linear map $x \mapsto 1 x$ of $\mathbb{R}^2$
given by the $2 \times 2$ identity matrix in the standard basis is the identity. -/
theorem intLin_one : intLin 1 = LinearMap.id := by
  rw [intLin, Matrix.map_one _ (map_zero _) (map_one _)]
  exact Matrix.toLpLin_one 2

/-- **The linear automorphism of a matrix in $\mathrm{GL}_2(\mathbb{Z})$.** For
$A \in \mathrm{GL}_2(\mathbb{Z})$, the real-linear automorphism $x \mapsto A x$ of $\mathbb{R}^2$,
with inverse $x \mapsto A^{-1} x$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
def intLinear (A : GL (Fin 2) ℤ) : E 2 ≃ₗ[ℝ] E 2 :=
  LinearEquiv.ofLinearMap (intLin A) (intLin ↑A⁻¹)
    (by rw [← intLin_mul, Units.mul_inv, intLin_one])
    (by rw [← intLin_mul, Units.inv_mul, intLin_one])

/-- **Coordinates of the image under a matrix of $\mathrm{GL}_2(\mathbb{Z})$.** For
$A = (a_{ij}) \in \mathrm{GL}_2(\mathbb{Z})$, a point $x = (x_1, x_2)$ of $\mathbb{R}^2$ and
$i \in \{1, 2\}$, the $i$-th coordinate of $A x$ is $a_{i1} x_1 + a_{i2} x_2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
@[simp]
theorem intLinear_apply (A : GL (Fin 2) ℤ) (x : E 2) (i : Fin 2) :
    intLinear A x i = ∑ j, ((A : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) * x j :=
  rfl

/-- **$\mathrm{GL}_2(\mathbb{Z})$ acting linearly on the plane.** The group homomorphism from
$\mathrm{GL}_2(\mathbb{Z})$ to the group of real-linear automorphisms of $\mathbb{R}^2$ that sends
$A$ to $x \mapsto A x$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
def intLinearHom : GL (Fin 2) ℤ →* (E 2 ≃ₗ[ℝ] E 2) where
  toFun := intLinear
  map_one' := by
    ext x : 1
    change intLin 1 x = x
    rw [intLin_one]
    rfl
  map_mul' A B := by
    ext x : 1
    change intLin (↑(A * B)) x = intLin A (intLin B x)
    rw [Units.val_mul, intLin_mul]
    rfl

/-- **The action homomorphism at a matrix.** For $A \in \mathrm{GL}_2(\mathbb{Z})$, the group
homomorphism from $\mathrm{GL}_2(\mathbb{Z})$ to the linear automorphisms of $\mathbb{R}^2$,
$B \mapsto (x \mapsto B x)$, sends $A$ to the linear automorphism $x \mapsto A x$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
@[simp]
theorem intLinearHom_apply (A : GL (Fin 2) ℤ) : intLinearHom A = intLinear A :=
  rfl

/-- `intLinear` is multiplicative. -/
private theorem intLinear_mul (A B : GL (Fin 2) ℤ) (x : E 2) :
    intLinear (A * B) x = intLinear A (intLinear B x) := by
  rw [← intLinearHom_apply, map_mul]
  rfl

/-- **The identity matrix acts trivially.** For every $x \in \mathbb{R}^2$, $1 x = x$, where $1$ is
the identity of $\mathrm{GL}_2(\mathbb{Z})$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem intLinear_one (x : E 2) : intLinear 1 x = x := by
  rw [← intLinearHom_apply, map_one]
  rfl

/-- **Matrix entries from the images of the basis vectors.** For
$A = (a_{ij}) \in \mathrm{GL}_2(\mathbb{Z})$ and $i, j \in \{1, 2\}$, the $i$-th coordinate of
$A e_j$ is $a_{ij}$, where $e_1 = (1, 0)$ and $e_2 = (0, 1)$ are the standard basis vectors of
$\mathbb{R}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem intLinear_single (A : GL (Fin 2) ℤ) (i j : Fin 2) :
    intLinear A (EuclideanSpace.single j 1) i = ((A : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
  simp [PiLp.single_apply]

/-- **A matrix is determined by its linear map.** The group homomorphism from
$\mathrm{GL}_2(\mathbb{Z})$ to the group of real-linear automorphisms of $\mathbb{R}^2$ that sends
$A$ to $x \mapsto A x$ is injective.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem intLinearHom_injective : Function.Injective intLinearHom := by
  intro A B h
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  have := congrArg (fun f : E 2 ≃ₗ[ℝ] E 2 ↦ f (EuclideanSpace.single j 1) i) h
  simp only [intLinearHom_apply, intLinear_single] at this
  exact_mod_cast this

/-- **Integer matrices preserve the integer lattice.** For $A \in \mathrm{GL}_2(\mathbb{Z})$ and
$v \in \mathbb{Z}^2$, also $A v \in \mathbb{Z}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem intLinear_mem_intLattice (A : GL (Fin 2) ℤ) {v : E 2} (hv : v ∈ intLattice) :
    intLinear A v ∈ intLattice := by
  intro i
  obtain ⟨m, hm⟩ := hv 0
  obtain ⟨n, hn⟩ := hv 1
  refine ⟨(A : Matrix (Fin 2) (Fin 2) ℤ) i 0 * m + (A : Matrix (Fin 2) (Fin 2) ℤ) i 1 * n, ?_⟩
  simp [Fin.sum_univ_two, hm, hn]

/-- An integer matrix in `GL₂(ℤ)` maps `ℤ²` onto itself. -/
private theorem intLinear_mem_intLattice_iff (A : GL (Fin 2) ℤ) {v : E 2} :
    intLinear A v ∈ intLattice ↔ v ∈ intLattice := by
  refine ⟨fun h ↦ ?_, intLinear_mem_intLattice A⟩
  have := intLinear_mem_intLattice A⁻¹ h
  rwa [← intLinear_mul, inv_mul_cancel, intLinear_one] at this

/-! ### Integral affine maps -/

/-- **Integral affine maps.** For $A \in \mathrm{GL}_2(\mathbb{Z})$ and $t \in \mathbb{R}^2$, the
invertible affine map $x \mapsto A x + t$ of $\mathbb{R}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
def affOfInt (A : GL (Fin 2) ℤ) (t : E 2) : AffineGroup 2 :=
  (intLinear A).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (E 2) t)

/-- **Evaluating an integral affine map.** For $A \in \mathrm{GL}_2(\mathbb{Z})$ and
$t, x \in \mathbb{R}^2$, the affine map $y \mapsto A y + t$ sends $x$ to $A x + t$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
@[simp]
theorem affOfInt_apply (A : GL (Fin 2) ℤ) (t x : E 2) : affOfInt A t x = intLinear A x + t := by
  simp [affOfInt, add_comm]

/-- **The linear part of an integral affine map.** For $A \in \mathrm{GL}_2(\mathbb{Z})$ and
$t \in \mathbb{R}^2$, the linear part of the affine map $x \mapsto A x + t$ of $\mathbb{R}^2$ is
$x \mapsto A x$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
@[simp]
theorem linear_affOfInt (A : GL (Fin 2) ℤ) (t : E 2) : (affOfInt A t).linear = intLinear A :=
  LinearEquiv.ext fun _ ↦ rfl

/-- **Composing integral affine maps.** For $A, B \in \mathrm{GL}_2(\mathbb{Z})$ and
$t, u \in \mathbb{R}^2$, the composite of $x \mapsto B x + u$ followed by $x \mapsto A x + t$ is
$x \mapsto (A B) x + (t + A u)$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem affOfInt_mul (A B : GL (Fin 2) ℤ) (t u : E 2) :
    affOfInt A t * affOfInt B u = affOfInt (A * B) (t + intLinear A u) := by
  ext x
  simp [intLinear_mul, map_add]
  abel

/-- **The identity as an integral affine map.** The affine map $x \mapsto 1 x + 0$ of
$\mathbb{R}^2$, with $1$ the identity of $\mathrm{GL}_2(\mathbb{Z})$, is the identity map.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem affOfInt_one_zero : affOfInt 1 0 = 1 := by
  ext x
  simp [intLinear_one]

/-- **The inverse of an integral affine map.** For $A \in \mathrm{GL}_2(\mathbb{Z})$ and
$t \in \mathbb{R}^2$, the inverse of the affine map $x \mapsto A x + t$ of $\mathbb{R}^2$ is
$x \mapsto A^{-1} x - A^{-1} t$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem affOfInt_inv (A : GL (Fin 2) ℤ) (t : E 2) :
    (affOfInt A t)⁻¹ = affOfInt A⁻¹ (-intLinear A⁻¹ t) := by
  rw [inv_eq_iff_mul_eq_one, affOfInt_mul, mul_inv_cancel, map_neg, ← intLinear_mul,
    mul_inv_cancel, intLinear_one, add_neg_cancel, affOfInt_one_zero]

/-- A translation is an integral affine map with linear part `1`. -/
private theorem constVAdd_eq_affOfInt (v : E 2) :
    AffineEquiv.constVAdd ℝ (E 2) v = affOfInt 1 v := by
  ext x
  simp [intLinear_one, add_comm]

/-- **An integral affine map determines its matrix and translation.** For
$A, B \in \mathrm{GL}_2(\mathbb{Z})$ and $t, u \in \mathbb{R}^2$, if the affine maps
$x \mapsto A x + t$ and $x \mapsto B x + u$ of $\mathbb{R}^2$ are equal, then $A = B$ and $t = u$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem affOfInt_injective {A B : GL (Fin 2) ℤ} {t u : E 2} (h : affOfInt A t = affOfInt B u) :
    A = B ∧ t = u := by
  refine ⟨intLinearHom_injective ?_, by simpa using congrArg (fun g : AffineGroup 2 ↦ g 0) h⟩
  simpa using congrArg AffineEquiv.linear h

/-- An affine map whose linear part is `intLinear A` is `affOfInt A (g 0)`. -/
private theorem eq_affOfInt_of_linear_eq {g : AffineGroup 2} {A : GL (Fin 2) ℤ}
    (h : g.linear = intLinear A) : g = affOfInt A (g 0) := by
  refine AffineEquiv.ext fun x ↦ ?_
  have hx := g.map_vadd 0 x
  simp only [vadd_eq_add, add_zero, h] at hx
  rw [hx, affOfInt_apply]

/-- Conjugation of integral affine maps. -/
private theorem conj_affOfInt (M A : GL (Fin 2) ℤ) (w u : E 2) :
    affOfInt M w * affOfInt A u * (affOfInt M w)⁻¹ =
      affOfInt (M * A * M⁻¹) (w + intLinear M u - intLinear (M * A * M⁻¹) w) := by
  rw [affOfInt_inv, affOfInt_mul, affOfInt_mul]
  congr 1
  rw [map_neg, ← intLinear_mul]
  abel

/-- Conjugation of integral affine maps, with the inverse on the left. -/
private theorem conj_affOfInt' (M A : GL (Fin 2) ℤ) (w u : E 2) :
    (affOfInt M w)⁻¹ * affOfInt A u * affOfInt M w =
      affOfInt (M⁻¹ * A * M) (intLinear M⁻¹ (u + intLinear A w - w)) := by
  rw [affOfInt_inv, affOfInt_mul, affOfInt_mul]
  congr 1
  rw [map_sub, map_add, ← intLinear_mul]
  abel

/-! ### Integral groups -/

/-- **The point group of a group of affine maps of the plane.** For a group $\Gamma$ of invertible
affine maps of $\mathbb{R}^2$, the subgroup of $\mathrm{GL}_2(\mathbb{Z})$ formed by the matrices
$A$ such that some element of $\Gamma$ has linear part $x \mapsto A x$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
def pointGroup (Γ : Subgroup (AffineGroup 2)) : Subgroup (GL (Fin 2) ℤ) :=
  (Γ.map AffineEquiv.linearHom).comap intLinearHom

/-- **Membership in the point group.** Let $\Gamma$ be a group of invertible affine maps of
$\mathbb{R}^2$ and $A \in \mathrm{GL}_2(\mathbb{Z})$. Then $A$ lies in the point group of $\Gamma$
if and only if some $g \in \Gamma$ has linear part $x \mapsto A x$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis. -/
theorem mem_pointGroup {Γ : Subgroup (AffineGroup 2)} {A : GL (Fin 2) ℤ} :
    A ∈ pointGroup Γ ↔ ∃ g ∈ Γ, g.linear = intLinear A :=
  Iff.rfl

/-- **Integral groups of affine maps of the plane.** A group $\Gamma$ of invertible affine maps of
$\mathbb{R}^2$ is integral if the linear part of each of its elements is $x \mapsto A x$ for some
$A \in \mathrm{GL}_2(\mathbb{Z})$, if for every $v \in \mathbb{R}^2$ it contains the translation
$x \mapsto x + v$ exactly when $v \in \mathbb{Z}^2$, and if its point group, the set of the
$A \in \mathrm{GL}_2(\mathbb{Z})$ such that some element of $\Gamma$ has linear part
$x \mapsto A x$, is finite.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
structure IsIntegralGroup (Γ : Subgroup (AffineGroup 2)) : Prop where
  /-- The linear part of every element is an integer matrix. -/
  exists_linear_eq : ∀ g ∈ Γ, ∃ A : GL (Fin 2) ℤ, g.linear = intLinear A
  /-- The translations in the group are exactly the translations by integer vectors. -/
  constVAdd_mem_iff : ∀ v : E 2, AffineEquiv.constVAdd ℝ (E 2) v ∈ Γ ↔ v ∈ intLattice
  /-- The point group is finite. -/
  finite_pointGroup : (pointGroup Γ : Set (GL (Fin 2) ℤ)).Finite

/-! ### Groups given by cocycles -/

/-- **Cocycles modulo the integer lattice.** For a subgroup $P$ of $\mathrm{GL}_2(\mathbb{Z})$, a
map $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$
if $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. The values of $t$ outside $P$
play no role.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
def IsCocycle (P : Subgroup (GL (Fin 2) ℤ)) (t : GL (Fin 2) ℤ → E 2) : Prop :=
  ∀ A ∈ P, ∀ B ∈ P, t A + intLinear A (t B) - t (A * B) ∈ intLattice

/-- **A cocycle is integral at the identity.** Let $P$ be a subgroup of $\mathrm{GL}_2(\mathbb{Z})$
and let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a cocycle on $P$ modulo
$\mathbb{Z}^2$, that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. Then
$t(1) \in \mathbb{Z}^2$, where $1$ is the identity matrix.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem IsCocycle.apply_one_mem {P : Subgroup (GL (Fin 2) ℤ)} {t : GL (Fin 2) ℤ → E 2}
    (ht : IsCocycle P t) : t 1 ∈ intLattice := by
  have h := ht 1 (one_mem P) 1 (one_mem P)
  rwa [intLinear_one, mul_one, add_sub_cancel_right] at h

/-- **The group of a cocycle.** Let $P$ be a subgroup of $\mathrm{GL}_2(\mathbb{Z})$ and let
$t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a cocycle on $P$ modulo $\mathbb{Z}^2$,
that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. The group $\Gamma(P, t)$ of
the invertible affine maps $x \mapsto A x + t(A) + n$ of $\mathbb{R}^2$ with $A \in P$ and
$n \in \mathbb{Z}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
def cocycleGroup (P : Subgroup (GL (Fin 2) ℤ)) (t : GL (Fin 2) ℤ → E 2) (ht : IsCocycle P t) :
    Subgroup (AffineGroup 2) where
  carrier := {g | ∃ A ∈ P, ∃ n ∈ intLattice, g = affOfInt A (t A + n)}
  mul_mem' := by
    rintro _ _ ⟨A, hA, n, hn, rfl⟩ ⟨B, hB, m, hm, rfl⟩
    refine ⟨A * B, mul_mem hA hB, t A + n + intLinear A (t B + m) - t (A * B), ?_, ?_⟩
    · have hk : t A + n + intLinear A (t B + m) - t (A * B) =
          (t A + intLinear A (t B) - t (A * B)) + n + intLinear A m := by
        rw [map_add]
        abel
      rw [hk]
      exact add_mem (add_mem (ht A hA B hB) hn) (intLinear_mem_intLattice A hm)
    · rw [affOfInt_mul]
      congr 1
      abel
  one_mem' :=
    ⟨1, one_mem P, -t 1, neg_mem ht.apply_one_mem, by rw [add_neg_cancel, affOfInt_one_zero]⟩
  inv_mem' := by
    rintro _ ⟨A, hA, n, hn, rfl⟩
    have h2 := ht A⁻¹ (inv_mem hA) A hA
    rw [inv_mul_cancel] at h2
    refine ⟨A⁻¹, inv_mem hA, -intLinear A⁻¹ (t A + n) - t A⁻¹, ?_, ?_⟩
    · have hk : -intLinear A⁻¹ (t A + n) - t A⁻¹ =
          -(t A⁻¹ + intLinear A⁻¹ (t A) - t 1) - t 1 - intLinear A⁻¹ n := by
        rw [map_add]
        abel
      rw [hk]
      exact sub_mem (sub_mem (neg_mem h2) ht.apply_one_mem) (intLinear_mem_intLattice _ hn)
    · rw [affOfInt_inv]
      congr 1
      abel

variable {P : Subgroup (GL (Fin 2) ℤ)} {t t' : GL (Fin 2) ℤ → E 2}

/-- **Membership in the group of a cocycle.** Let $P$ be a subgroup of $\mathrm{GL}_2(\mathbb{Z})$
and let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a cocycle on $P$ modulo
$\mathbb{Z}^2$, that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. Write
$\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of $\mathbb{R}^2$ with
$A \in P$ and $n \in \mathbb{Z}^2$. An invertible affine map $g$ of $\mathbb{R}^2$ lies in
$\Gamma(P, t)$ if and only if $g$ is $x \mapsto A x + t(A) + n$ for some $A \in P$ and
$n \in \mathbb{Z}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem mem_cocycleGroup {ht : IsCocycle P t} {g : AffineGroup 2} :
    g ∈ cocycleGroup P t ht ↔ ∃ A ∈ P, ∃ n ∈ intLattice, g = affOfInt A (t A + n) :=
  Iff.rfl

/-- **Integral affine maps in the group of a cocycle.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$ and let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a
cocycle on $P$ modulo $\mathbb{Z}^2$, that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all
$A, B \in P$. Write $\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of
$\mathbb{R}^2$ with $A \in P$ and $n \in \mathbb{Z}^2$. For $A \in \mathrm{GL}_2(\mathbb{Z})$ and
$u \in \mathbb{R}^2$, the map $x \mapsto A x + u$ lies in $\Gamma(P, t)$ if and only if $A \in P$
and $u - t(A) \in \mathbb{Z}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem affOfInt_mem_cocycleGroup {ht : IsCocycle P t} {A : GL (Fin 2) ℤ} {u : E 2} :
    affOfInt A u ∈ cocycleGroup P t ht ↔ A ∈ P ∧ u - t A ∈ intLattice := by
  constructor
  · intro h
    obtain ⟨B, hB, n, hn, h⟩ := mem_cocycleGroup.1 h
    obtain ⟨rfl, rfl⟩ := affOfInt_injective h
    exact ⟨hB, by rwa [add_sub_cancel_left]⟩
  · rintro ⟨hA, hu⟩
    exact mem_cocycleGroup.2 ⟨A, hA, u - t A, hu, by congr 1; abel⟩

/-- **The point group of the group of a cocycle.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$ and let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a
cocycle on $P$ modulo $\mathbb{Z}^2$, that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all
$A, B \in P$. Write $\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of
$\mathbb{R}^2$ with $A \in P$ and $n \in \mathbb{Z}^2$. The point group of $\Gamma(P, t)$, the set
of the $A \in \mathrm{GL}_2(\mathbb{Z})$ such that some element of $\Gamma(P, t)$ has linear part
$x \mapsto A x$, is $P$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem pointGroup_cocycleGroup (ht : IsCocycle P t) : pointGroup (cocycleGroup P t ht) = P := by
  ext A
  rw [mem_pointGroup]
  constructor
  · rintro ⟨g, hg, hgA⟩
    obtain ⟨B, hB, n, hn, rfl⟩ := mem_cocycleGroup.1 hg
    rw [linear_affOfInt] at hgA
    have hBA : B = A := intLinearHom_injective (show intLinearHom B = intLinearHom A from hgA)
    rwa [← hBA]
  · intro hA
    exact ⟨affOfInt A (t A + 0), mem_cocycleGroup.2 ⟨A, hA, 0, zero_mem _, rfl⟩,
      linear_affOfInt _ _⟩

/-- **The group of a cocycle on a finite group is integral.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$ and let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a
cocycle on $P$ modulo $\mathbb{Z}^2$, that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all
$A, B \in P$. Write $\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of
$\mathbb{R}^2$ with $A \in P$ and $n \in \mathbb{Z}^2$. If $P$ is finite, then $\Gamma(P, t)$ is
integral.

A group $\Gamma$ of invertible affine maps of $\mathbb{R}^2$ is integral if the linear part of each
of its elements is $x \mapsto A x$ for some $A \in \mathrm{GL}_2(\mathbb{Z})$, if it contains the
translation $x \mapsto x + v$ exactly when $v \in \mathbb{Z}^2$, and if its point group is finite;
the point group of $\Gamma$ is the set of the $A \in \mathrm{GL}_2(\mathbb{Z})$ such that some
element of $\Gamma$ has linear part $x \mapsto A x$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem isIntegralGroup_cocycleGroup (ht : IsCocycle P t)
    (hP : (P : Set (GL (Fin 2) ℤ)).Finite) : IsIntegralGroup (cocycleGroup P t ht) where
  exists_linear_eq g hg := by
    obtain ⟨A, hA, n, hn, rfl⟩ := mem_cocycleGroup.1 hg
    exact ⟨A, linear_affOfInt _ _⟩
  constVAdd_mem_iff v := by
    rw [constVAdd_eq_affOfInt, affOfInt_mem_cocycleGroup]
    refine ⟨fun h ↦ ?_, fun hv ↦ ⟨one_mem P, sub_mem hv ht.apply_one_mem⟩⟩
    simpa using add_mem h.2 ht.apply_one_mem
  finite_pointGroup := by
    rw [pointGroup_cocycleGroup]
    exact hP

/-- **Cocycles that agree modulo the lattice give the same group.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$ and let $t, t' \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be
cocycles on $P$ modulo $\mathbb{Z}^2$: $t(A) + A\,t(B) - t(AB)$ and $t'(A) + A\,t'(B) - t'(AB)$ lie
in $\mathbb{Z}^2$ for all $A, B \in P$. If $t(A) - t'(A) \in \mathbb{Z}^2$ for every $A \in P$, then
the groups of the affine maps $x \mapsto A x + t(A) + n$ and $x \mapsto A x + t'(A) + n$, with
$A \in P$ and $n \in \mathbb{Z}^2$, are equal.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem cocycleGroup_congr (ht : IsCocycle P t) (ht' : IsCocycle P t')
    (h : ∀ A ∈ P, t A - t' A ∈ intLattice) : cocycleGroup P t ht = cocycleGroup P t' ht' := by
  ext g
  constructor
  · intro hg
    obtain ⟨A, hA, n, hn, rfl⟩ := mem_cocycleGroup.1 hg
    refine affOfInt_mem_cocycleGroup.2 ⟨hA, ?_⟩
    have hk : t A + n - t' A = n + (t A - t' A) := by abel
    rw [hk]
    exact add_mem hn (h A hA)
  · intro hg
    obtain ⟨A, hA, n, hn, rfl⟩ := mem_cocycleGroup.1 hg
    refine affOfInt_mem_cocycleGroup.2 ⟨hA, ?_⟩
    have hk : t' A + n - t A = n - (t A - t' A) := by abel
    rw [hk]
    exact sub_mem hn (h A hA)

/-- Two elements of an integral group with the same linear part differ by an integer
translation. -/
private theorem IsIntegralGroup.sub_mem_intLattice {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) {A : GL (Fin 2) ℤ} {u u' : E 2} (hu : affOfInt A u ∈ Γ)
    (hu' : affOfInt A u' ∈ Γ) : u - u' ∈ intLattice := by
  rw [← hΓ.constVAdd_mem_iff, constVAdd_eq_affOfInt]
  have h := mul_mem hu (inv_mem hu')
  rwa [affOfInt_inv, affOfInt_mul, mul_inv_cancel, map_neg, ← intLinear_mul, mul_inv_cancel,
    intLinear_one, ← sub_eq_add_neg] at h

/-- An integral group is stable under changing translation parts by integer vectors. -/
private theorem IsIntegralGroup.affOfInt_add_mem {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) {A : GL (Fin 2) ℤ} {u n : E 2} (hu : affOfInt A u ∈ Γ)
    (hn : n ∈ intLattice) : affOfInt A (u + n) ∈ Γ := by
  have h := mul_mem ((hΓ.constVAdd_mem_iff n).2 hn) hu
  rwa [constVAdd_eq_affOfInt, affOfInt_mul, one_mul, intLinear_one, add_comm] at h

/-- **Every integral group is the group of a cocycle.** Let $\Gamma$ be an integral group of
invertible affine maps of $\mathbb{R}^2$ and $P$ its point group. Then there is a map
$t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ with $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$
for all $A, B \in P$ such that $\Gamma$ is the group of the affine maps $x \mapsto A x + t(A) + n$
with $A \in P$ and $n \in \mathbb{Z}^2$.

A group $\Gamma$ of invertible affine maps of $\mathbb{R}^2$ is integral if the linear part of each
of its elements is $x \mapsto A x$ for some $A \in \mathrm{GL}_2(\mathbb{Z})$, if it contains the
translation $x \mapsto x + v$ exactly when $v \in \mathbb{Z}^2$, and if its point group is finite;
the point group of $\Gamma$ is the set of the $A \in \mathrm{GL}_2(\mathbb{Z})$ such that some
element of $\Gamma$ has linear part $x \mapsto A x$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem IsIntegralGroup.exists_eq_cocycleGroup {Γ : Subgroup (AffineGroup 2)}
    (hΓ : IsIntegralGroup Γ) :
    ∃ t : GL (Fin 2) ℤ → E 2, ∃ ht : IsCocycle (pointGroup Γ) t,
      Γ = cocycleGroup (pointGroup Γ) t ht := by
  have hspec : ∀ A ∈ pointGroup Γ, ∃ u, affOfInt A u ∈ Γ := by
    intro A hA
    obtain ⟨g, hg, hgA⟩ := mem_pointGroup.1 hA
    refine ⟨g 0, ?_⟩
    rw [← eq_affOfInt_of_linear_eq hgA]
    exact hg
  choose! t htΓ using hspec
  have ht : IsCocycle (pointGroup Γ) t := by
    intro A hA B hB
    have h := mul_mem (htΓ A hA) (htΓ B hB)
    rw [affOfInt_mul] at h
    exact hΓ.sub_mem_intLattice h (htΓ _ (mul_mem hA hB))
  refine ⟨t, ht, le_antisymm (fun g hg ↦ ?_) (fun g hg ↦ ?_)⟩
  · obtain ⟨A, hA⟩ := hΓ.exists_linear_eq g hg
    have hA' : A ∈ pointGroup Γ := mem_pointGroup.2 ⟨g, hg, hA⟩
    rw [eq_affOfInt_of_linear_eq hA] at hg ⊢
    exact affOfInt_mem_cocycleGroup.2 ⟨hA', hΓ.sub_mem_intLattice hg (htΓ A hA')⟩
  · obtain ⟨A, hA, n, hn, rfl⟩ := mem_cocycleGroup.1 hg
    exact hΓ.affOfInt_add_mem (htΓ A hA) hn

/-- **Changing a cocycle by a coboundary.** Let $P$ be a subgroup of $\mathrm{GL}_2(\mathbb{Z})$ and
let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a cocycle on $P$ modulo $\mathbb{Z}^2$,
that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$. For every
$s \in \mathbb{R}^2$, the map $A \mapsto t(A) + s - A s$ is again a cocycle on $P$ modulo
$\mathbb{Z}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem IsCocycle.translate (ht : IsCocycle P t) (s : E 2) :
    IsCocycle P fun A ↦ t A + s - intLinear A s := by
  intro A hA B hB
  have h : t A + s - intLinear A s + intLinear A (t B + s - intLinear B s) -
      (t (A * B) + s - intLinear (A * B) s) = t A + intLinear A (t B) - t (A * B) := by
    rw [intLinear_mul, map_sub, map_add]
    abel
  dsimp only
  rw [h]
  exact ht A hA B hB

/-- **Conjugating the group of a cocycle by a translation.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$ and let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a
cocycle on $P$ modulo $\mathbb{Z}^2$, that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all
$A, B \in P$. Write $\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of
$\mathbb{R}^2$ with $A \in P$ and $n \in \mathbb{Z}^2$. For $s \in \mathbb{R}^2$ and the translation
$\tau_s \colon x \mapsto x + s$, $\tau_s \Gamma(P, t) \tau_s^{-1} = \Gamma(P, t_s)$, where
$t_s(A) = t(A) + s - A s$; the map $t_s$ is again a cocycle on $P$ modulo $\mathbb{Z}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem conjBy_constVAdd_cocycleGroup (ht : IsCocycle P t) (s : E 2) :
    conjBy (AffineEquiv.constVAdd ℝ (E 2) s) (cocycleGroup P t ht) =
      cocycleGroup P (fun A ↦ t A + s - intLinear A s) (ht.translate s) := by
  rw [constVAdd_eq_affOfInt]
  ext g
  constructor
  · intro hg
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hg
    obtain ⟨A, hA, n, hn, rfl⟩ := mem_cocycleGroup.1 hh
    change affOfInt 1 s * affOfInt A (t A + n) * (affOfInt 1 s)⁻¹ ∈ _
    rw [conj_affOfInt]
    simp only [inv_one, mul_one, one_mul, intLinear_one]
    refine affOfInt_mem_cocycleGroup.2 ⟨hA, ?_⟩
    convert hn using 1
    abel
  · intro hg
    obtain ⟨A, hA, n, hn, rfl⟩ := mem_cocycleGroup.1 hg
    rw [mem_conjBy, conj_affOfInt']
    simp only [inv_one, mul_one, one_mul, intLinear_one]
    refine affOfInt_mem_cocycleGroup.2 ⟨hA, ?_⟩
    convert hn using 1
    abel

/-- **Conjugating a cocycle by an integer matrix.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$ and let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a
cocycle on $P$ modulo $\mathbb{Z}^2$, that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all
$A, B \in P$. For $M \in \mathrm{GL}_2(\mathbb{Z})$, the map $A \mapsto M\,t(M^{-1} A M)$ is a
cocycle modulo $\mathbb{Z}^2$ on the conjugate subgroup $M P M^{-1}$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem IsCocycle.conj (ht : IsCocycle P t) (M : GL (Fin 2) ℤ) :
    IsCocycle (P.map (MulAut.conj M).toMonoidHom) fun A ↦ intLinear M (t (M⁻¹ * A * M)) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
  have hc : ∀ C : GL (Fin 2) ℤ, M⁻¹ * (M * C * M⁻¹) * M = C := fun C ↦ by group
  have hAB : M * A * M⁻¹ * (M * B * M⁻¹) = M * (A * B) * M⁻¹ := by group
  have h := intLinear_mem_intLattice M (ht A hA B hB)
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hAB, hc, map_sub, map_add,
    ← intLinear_mul, inv_mul_cancel_right] at h ⊢
  exact h

/-- **Conjugating the group of a cocycle by an integer matrix.** Let $P$ be a subgroup of
$\mathrm{GL}_2(\mathbb{Z})$ and let $t \colon \mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ be a
cocycle on $P$ modulo $\mathbb{Z}^2$, that is, $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all
$A, B \in P$. Write $\Gamma(P, t)$ for the group of the affine maps $x \mapsto A x + t(A) + n$ of
$\mathbb{R}^2$ with $A \in P$ and $n \in \mathbb{Z}^2$. For $M \in \mathrm{GL}_2(\mathbb{Z})$ and
the linear map $\mu \colon x \mapsto M x$,
$\mu \, \Gamma(P, t) \, \mu^{-1} = \Gamma(M P M^{-1}, t^M)$, where $t^M(A) = M\,t(M^{-1} A M)$; the
map $t^M$ is a cocycle on $M P M^{-1}$ modulo $\mathbb{Z}^2$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem conjBy_affOfInt_cocycleGroup (ht : IsCocycle P t) (M : GL (Fin 2) ℤ) :
    conjBy (affOfInt M 0) (cocycleGroup P t ht) =
      cocycleGroup (P.map (MulAut.conj M).toMonoidHom) (fun A ↦ intLinear M (t (M⁻¹ * A * M)))
        (ht.conj M) := by
  have hc : ∀ C : GL (Fin 2) ℤ, M⁻¹ * (M * C * M⁻¹) * M = C := fun C ↦ by group
  ext g
  constructor
  · intro hg
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hg
    obtain ⟨A, hA, n, hn, rfl⟩ := mem_cocycleGroup.1 hh
    change affOfInt M 0 * affOfInt A (t A + n) * (affOfInt M 0)⁻¹ ∈ _
    rw [conj_affOfInt, affOfInt_mem_cocycleGroup]
    refine ⟨Subgroup.mem_map.2 ⟨A, hA, rfl⟩, ?_⟩
    simp only [hc, map_zero, zero_add, sub_zero, map_add, add_sub_cancel_left]
    exact intLinear_mem_intLattice M hn
  · intro hg
    obtain ⟨_, ⟨A, hA, rfl⟩, n, hn, rfl⟩ := mem_cocycleGroup.1 hg
    rw [mem_conjBy, conj_affOfInt', affOfInt_mem_cocycleGroup]
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hc, map_zero, add_zero, sub_zero,
      map_add, ← intLinear_mul, inv_mul_cancel, intLinear_one, add_sub_cancel_left]
    exact ⟨hA, intLinear_mem_intLattice _ hn⟩

/-- **The zero cocycle.** For every subgroup $P$ of $\mathrm{GL}_2(\mathbb{Z})$, the zero map
$\mathrm{GL}_2(\mathbb{Z}) \to \mathbb{R}^2$ is a cocycle on $P$ modulo $\mathbb{Z}^2$, that is, a
map $t$ with $t(A) + A\,t(B) - t(AB) \in \mathbb{Z}^2$ for all $A, B \in P$.

Here $\mathrm{GL}_2(\mathbb{Z})$ is the group of invertible $2 \times 2$ integer matrices whose
inverse has integer entries, a matrix $A$ acting on the Euclidean plane $\mathbb{R}^2$ by
$x \mapsto A x$ in the standard basis, and $\mathbb{Z}^2$ is the set of points of $\mathbb{R}^2$
with integer coordinates. -/
theorem isCocycle_zero : IsCocycle P 0 := by
  intro A _ B _
  simp only [Pi.zero_apply, map_zero, add_zero, sub_zero]
  exact zero_mem _

end MathlibExt.Geometry.Wallpaper
