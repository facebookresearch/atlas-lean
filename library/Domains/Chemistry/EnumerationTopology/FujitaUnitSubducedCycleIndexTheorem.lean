/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.EnumerationTopology.LigandAssignments
public import MathlibExt.GroupTheory.GroupAction.MarkTable

/-! # Fujita's unit-subduced-cycle-index theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Conjugate to a subgroup.** For a group $G$, a predicate $P$ on $G$ and a subgroup $K$, the
set $\{x \in G : P(x)\}$ is conjugate to $K$ if there is $g \in G$ such that, for every
$x \in G$, $P(x)$ holds exactly when $g x g^{-1} \in K$.

Source: derived here. -/
def IsConjugateTo {G : Type} [Group G] (P : G → Prop) (K : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, P x ↔ g * x * g⁻¹ ∈ K

private theorem comp_smul_mem_contentMaps {G : Type} [Group G]
    {X : Type} [MulAction G X] {L : Type} (θ : L → ℕ)
    {f : X → L} (hf : f ∈ contentMaps X L θ) (g : G) :
    (fun x => f (g⁻¹ • x)) ∈ contentMaps X L θ := by
  intro l
  let e : {x : X // f x = l} ≃ {x : X // f (g⁻¹ • x) = l} :=
    { toFun := fun x => ⟨g • x.1, by simp [x.2]⟩
      invFun := fun y => ⟨g⁻¹ • y.1, y.2⟩
      left_inv := fun ⟨x, _⟩ => by simp
      right_inv := fun ⟨y, _⟩ => by simp }
  exact (Nat.card_congr e.symm).trans (hf l)

private theorem mark_and_burnside_content {G : Type} [Group G]
    (X : Type) [MulAction G X] [Finite X] (L : Type) [Finite L]
    {s : ℕ} (K : Fin (s + 1) → Subgroup G)
    (hK_uniq : ∀ H : Subgroup G, ∃! j, IsConjugateTo (· ∈ H) (K j))
    (θ : L → ℕ) :
    let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ :=
      Matrix.of fun i j => (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)
    let F : Fin (s + 1) → ℚ := fun i =>
      (Nat.card {f : X → L //
        f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} : ℚ)
    let A : Fin (s + 1) → ℚ := fun j =>
      (Nat.card {o : Isomers G X L θ // ∃ f, Quot.mk _ f = o ∧
        IsConjugateTo (fun g => ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)} : ℚ)
    F = Matrix.vecMul A M.transpose ∧ ∑ j, A j = (Nat.card (Isomers G X L θ) : ℚ) := by
  let instMA : MulAction G (contentMaps X L θ) :=
    { smul := fun g f => ⟨fun x => f.1 (g⁻¹ • x), comp_smul_mem_contentMaps θ f.2 g⟩
      one_smul := fun f => Subtype.ext <| funext fun x => by
        change f.1 ((1 : G)⁻¹ • x) = f.1 x
        rw [inv_one, one_smul]
      mul_smul := fun g₁ g₂ f => Subtype.ext <| funext fun x => by
        change f.1 ((g₁ * g₂)⁻¹ • x) = f.1 (g₂⁻¹ • (g₁⁻¹ • x))
        rw [mul_inv_rev, mul_smul] }
  have hsmul : ∀ (g : G) (f : contentMaps X L θ) (x : X),
      (g • f : contentMaps X L θ).1 x = f.1 (g⁻¹ • x) := fun _ _ _ => rfl
  have hsame : ∀ a b : contentMaps X L θ,
      IsSameIsomer G (a : X → L) b ↔ ∃ g : G, g • a = b := fun a b => by
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨g, Subtype.ext <| funext fun x => (hsmul g a x).trans (hg x).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, fun x => hsmul g a x⟩
  let eIso : Isomers G X L θ ≃ MulAction.orbitRel.Quotient G (contentMaps X L θ) :=
    { toFun := Quot.lift (Quotient.mk (MulAction.orbitRel G (contentMaps X L θ))) fun a b h =>
        @Quotient.sound _ (MulAction.orbitRel G (contentMaps X L θ)) _ _ <|
          MulAction.orbitRel_apply.mpr <| MulAction.mem_orbit_iff.mpr <| by
            obtain ⟨g, rfl⟩ := (hsame a b).mp h
            exact ⟨g⁻¹, inv_smul_smul g a⟩
      invFun := fun q => Quotient.liftOn q (Quot.mk _) fun a b h => by
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
        exact Quot.sound ((hsame a b).mpr ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩)
      left_inv := fun q => Quot.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
  have heIso_mk : ∀ f : contentMaps X L θ, eIso (Quot.mk _ f) = Quotient.mk'' f := fun _ => rfl
  have hstab_iff : ∀ (f : contentMaps X L θ) (g : G),
      (∀ x, f.1 (g⁻¹ • x) = f.1 x) ↔ g ∈ MulAction.stabilizer G f := fun f g => by
    constructor
    · intro hg
      exact Subtype.ext <| funext fun x => (hsmul g f x).trans (hg x)
    · intro hg x
      exact (hsmul g f x).symm.trans (congrFun (congrArg Subtype.val hg) x)
  obtain ⟨hvec, hsum⟩ := MulAction.burnside_mark_table (Y := contentMaps X L θ) K hK_uniq
  have hF_eq : ∀ i,
      (Nat.card {f : X → L //
        f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} : ℚ) =
        (Nat.card {y : contentMaps X L θ // ∀ k ∈ K i, k • y = y} : ℚ) := fun i => by
    let eF : {f : X → L //
          f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} ≃
        {y : contentMaps X L θ // ∀ k ∈ K i, k • y = y} :=
      { toFun := fun f => ⟨⟨f.1, f.2.1⟩, fun k hk =>
          (hstab_iff ⟨f.1, f.2.1⟩ k).mp (f.2.2 k hk)⟩
        invFun := fun y => ⟨y.1.1, y.1.2, fun k hk =>
          (hstab_iff y.1 k).mpr (y.2 k hk)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr eF)
  have hA_eq : ∀ j,
      (Nat.card {o : Isomers G X L θ // ∃ f, Quot.mk _ f = o ∧
        IsConjugateTo (fun g =>
          ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)} : ℚ) =
        (Nat.card {o : MulAction.orbitRel.Quotient G (contentMaps X L θ) //
          ∃ y, Quotient.mk'' y = o ∧ ∃ g : G,
            ∀ x : G, x ∈ MulAction.stabilizer G y ↔ g * x * g⁻¹ ∈ K j} : ℚ) :=
    fun j => by
      let eA : {o : Isomers G X L θ // ∃ f, Quot.mk _ f = o ∧
            IsConjugateTo (fun g =>
              ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)} ≃
          {o : MulAction.orbitRel.Quotient G (contentMaps X L θ) //
            ∃ y, Quotient.mk'' y = o ∧ ∃ g : G,
              ∀ x : G, x ∈ MulAction.stabilizer G y ↔ g * x * g⁻¹ ∈ K j} :=
        Equiv.subtypeEquiv eIso fun o => by
          constructor
          · rintro ⟨f, rfl, g, hg⟩
            exact ⟨f, heIso_mk f, g, fun x => (hstab_iff f x).symm.trans (hg x)⟩
          · rintro ⟨y, hy, g, hg⟩
            refine ⟨y, eIso.injective ((heIso_mk y).trans hy), g, fun x => ?_⟩
            exact (hstab_iff y x).trans (hg x)
      exact congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr eA)
  refine ⟨funext fun i => ?_, ?_⟩
  · have hrow := congrFun hvec i
    rw [hF_eq i]
    simpa only [funext hA_eq] using hrow
  · rw [show (Nat.card (Isomers G X L θ) : ℚ) =
      (Nat.card (MulAction.orbitRel.Quotient G (contentMaps X L θ)) : ℚ) from
      congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr eIso)]
    simpa only [funext hA_eq] using hsum

/-- **Fujita's unit-subduced-cycle-index theorem.** Extends the mark-table and subduced
cycle-index formulas of S. Fujita and of W. Hässelbarth and A. Kerber (cited below) with the
prescribed-content coefficient formula and the total-orbit sum derived here. Let a finite
group $G$ act on a finite set $X$ of sites, let $L$ be a finite set of ligand types, and let
$K_0, \dots, K_s$ be subgroups of $G$ such that every subgroup of $G$ is conjugate to exactly one
$K_j$, ordered with $|K_0| \le \dots \le |K_s|$ (the endpoint hypotheses $K_0 = \{e\}$ and
$K_s = G$ are retained in the signature as ordering conventions and are not used by the proof).
Let every orbit $\alpha$ of $G$ on $X$ contain a point whose stabilizer is $K_{j(\alpha)}$. Let
$M$ be the $(s+1) \times (s+1)$ matrix over $\mathbb{Q}$ whose entry $M_{ij}$ is the number of
cosets in $G/K_j$ fixed by every element of $K_i$. Then

1. $M_{ij} = 0$ for $i > j$, $M_{ii} > 0$ for every $i$, and $\det M$ is invertible;
2. for every content $\theta : L \to \mathbb{N}$, let $F_i(\theta)$ be the number of maps
   $f : X \to L$ of content $\theta$ (with $\theta(\ell)$ sites of type $\ell$ for every $\ell$)
   such that $f(k^{-1} x) = f(x)$ for all $k \in K_i$ and $x \in X$, and let $A_j(\theta)$ be
   the number of isomers of content $\theta$ (orbits of $G$ on these maps for
   $f \mapsto f \circ g^{-1}$) containing a map whose stabilizer
   $\{g \in G : f(g^{-1} x) = f(x) \text{ for all } x\}$ is conjugate to $K_j$. Then
   $F_i(\theta)$ equals the coefficient of $\prod_\ell x_\ell^{\theta(\ell)}$ in the polynomial
   $\prod_\alpha \prod_O p_{|O|}$, where $\alpha$ runs over the orbits of $G$ on $X$, $O$ over
   the orbits of $K_i$ on $G/K_{j(\alpha)}$, and $p_d = \sum_{\ell \in L} x_\ell^d$ (derived
   here); $F(\theta) = A(\theta)\,M^{\mathsf T}$ and
   $A(\theta) = F(\theta)\,(M^{\mathsf T})^{-1}$ as row vectors; and $\sum_j A_j(\theta)$ is the
   number of isomers of content $\theta$ (derived here).

Here an infinite set counts as having $0$ elements, and products are over finite index sets.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§9, pp. 201–204: the numbers of invariant elements through
the table of marks and the numbers of orbits of each stabilizer class, p. 202; the table of
marks triangular with nonzero diagonal entries for the classes ordered by decreasing subgroup
size, p. 203; Burnside's lemma 9.2 and Corollary 9.3, p. 204). S. Fujita, *Standard mark table
and standard USCI-CF table of the point group $D_{6h}$. Unification of candidates derived from
different $D_{6h}$-skeletons*, MATCH Commun. Math. Comput. Chem. 87 (2022), 481–525 (§5, pp.
498–499: the subduced cycle index of a skeleton as the product, over its orbits, of the unit
subduced cycle indices of their coset representations; §6, p. 500: the fixed-point-matrix
method, which obtains the numbers of derivatives of each symmetry from subduced cycle indices
and the mark table), and *Restricted enumerations by the unit-subduced-cycle-index (USCI)
approach. III. The restricted-partial-cycle-index (RPCI) method for treating interactions between
two or more orbits*, MATCH Commun. Math. Comput. Chem. 69 (2013), 311–332 (§2.1, pp. 312–313:
the numbers of fixed points, read off subduced cycle indices, multiplied by the inverse mark
table to give the numbers of derivatives of each subgroup; §2.2, p. 314: the form without
chirality fittingness), both crediting S. Fujita, *Subduction of coset representations. An
application to enumeration of chemical structures with achiral and chiral ligands*, J. Math.
Chem. 5 (1990), 121–156. The cited sources do not state the coefficient form of $F_i(\theta)$
with the power sums $p_d$ or the count $\sum_j A_j(\theta)$ of all isomers; those clauses are
derived here, and the endpoint hypotheses $K_0 = \{e\}$ and $K_s = G$ are retained as ordering
conventions not used by the proof. -/
public theorem fujita_usci :
    ∀ (G : Type) [Group G] [Finite G] (X : Type) [MulAction G X] [Finite X]
      (L : Type) [Fintype L] (s : ℕ) (K : Fin (s + 1) → Subgroup G),
      (∀ H : Subgroup G, ∃! j, IsConjugateTo (· ∈ H) (K j)) →
      Monotone (fun j => Nat.card (K j)) → K 0 = ⊥ → K (Fin.last s) = ⊤ →
      ∀ typ : MulAction.orbitRel.Quotient G X → Fin (s + 1),
        (∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α)) →
        let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ :=
          Matrix.of fun i j => (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)
        (∀ a b, b < a → M a b = 0) ∧ (∀ a, 0 < M a a) ∧ IsUnit M.det ∧
        ∀ θ : L → ℕ,
          let F : Fin (s + 1) → ℚ := fun i =>
            (Nat.card {f : X → L // f ∈ contentMaps X L θ ∧
              ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} : ℚ)
          let A : Fin (s + 1) → ℚ := fun j =>
            (Nat.card {o : Isomers G X L θ // ∃ f, Quot.mk _ f = o ∧
              IsConjugateTo (fun g =>
                ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)} : ℚ)
          (∀ i, F i = (∏ᶠ α, ∏ᶠ o : MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α)),
            MvPolynomial.psum L ℚ (Nat.card o.orbit)).coeff
              (Finsupp.equivFunOnFinite.symm θ)) ∧
          F = Matrix.vecMul A M.transpose ∧
          A = Matrix.vecMul F M.transpose⁻¹ ∧
          ∑ j, A j = (Nat.card (Isomers G X L θ) : ℚ) := by
  intro G _ _ X _ _ L _ s K hK_uniq hK_mono _ _ typ htyp M
  have hbelow : ∀ a b, b < a → M a b = 0 := fun a b hba =>
    MulAction.mark_below_diag_zero K hK_uniq hK_mono hba
  have hdiag : ∀ a, 0 < M a a := fun a => MulAction.mark_diag_pos (K a)
  have hdet : IsUnit M.det := MulAction.isUnit_det_markMatrix K hK_uniq hK_mono
  have htyp_stab : ∀ α, ∃ x ∈ α.orbit, MulAction.stabilizer G x = K (typ α) := fun α => by
    obtain ⟨x, hx_orb, hx_stab⟩ := htyp α
    exact ⟨x, hx_orb, SetLike.ext hx_stab⟩
  refine ⟨hbelow, hdiag, hdet, fun θ => ?_⟩
  intro F A
  obtain ⟨hvec, hsum⟩ := mark_and_burnside_content X L K hK_uniq θ
  have hinv : A = Matrix.vecMul F M.transpose⁻¹ := by
    have hdetT : IsUnit M.transpose.det := by rwa [Matrix.det_transpose]
    rw [show F = Matrix.vecMul A M.transpose from hvec,
      Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdetT, Matrix.vecMul_one]
  refine ⟨fun i => ?_, hvec, hinv, hsum⟩
  exact MulAction.card_fixed_fun_content_eq_coeff_finprod K typ htyp_stab (K i) θ

end WantedExt.Chemistry.EnumerationTopology
