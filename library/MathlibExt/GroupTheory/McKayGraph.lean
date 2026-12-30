/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.QuiverGIT
public import MathlibExt.GroupTheory.UniqueIrreducibleRepresentationsSU2Kourovka16Problem58
public import MathlibExt.RepresentationTheory.RepresentationMultiplicity
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.Character
import MathlibExt.RepresentationTheory.CharacterInnerProduct

/-!
# McKay graphs of finite-group representations

This module constructs the McKay graph of a finite group $G$ and a finite-dimensional complex
representation $V$ of $G$: its vertices are the finitely many isomorphism classes of irreducible
complex representations of $G$, and the arrows from $U$ to $W$ count the multiplicity of $W$ in
$V \otimes U$.

The definitions keep the full names of the wanted statement they provide.
-/

namespace WantedExt.GroupTheory.McKayGraphWanted

open MathlibExt.AlgebraicGeometry.QuiverGIT (FiniteQuiver)
open MathlibExt.GroupTheory.UniqueIrreducibleRepresentationsSU2Kourovka16Problem58Wanted
  (IsIrreducibleRep)

@[expose] public section

/-- **Data of a McKay graph.** For a finite group $G$ and a finite-dimensional complex
representation $V$ of $G$, the data of a McKay graph of $(G, V)$: a finite quiver; for each vertex
$v$ a dimension $d_v$, a homomorphism $G \to \mathrm{GL}_{d_v}(\mathbb C)$ and an action of $G$
on the column vectors $\mathbb C^{d_v}$; and a number of edges between any two vertices.

The Lean form is introduced here.

Source: as packaged for the McKay graph defined on the repository page `mckay-graph.md` in the
folder `finite-subgroups-and-mckay-graphs` under
`graph/roadmap/GroupTheory/linear-groups/the-special-unitary-group-su-2`, which credits
[A. Aizenbud and I. Entova-Aizenbud, *McKay trees* (§2.3, Definition 2.9, p. 518; see also §1.1,
p. 513)][aizenbud2023mckay] (not read; unverified). -/
structure McKayData (G : Type*) [Group G] [Fintype G] (W : Type*)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρV : Representation ℂ G W) where
  /-- The finite quiver of the graph. -/
  quiver : FiniteQuiver
  /-- The dimension $d_v$ of the representation at the vertex $v$. -/
  dim : quiver.Vertex → ℕ
  /-- The homomorphism $G \to \mathrm{GL}_{d_v}(\mathbb C)$ at the vertex $v$. -/
  mrep : (v : quiver.Vertex) → (G →* Matrix.GeneralLinearGroup (Fin (dim v)) ℂ)
  /-- The action of $G$ on the column vectors $\mathbb C^{d_v}$ at the vertex $v$. -/
  lrep : (v : quiver.Vertex) → Representation ℂ G (Fin (dim v) → ℂ)
  /-- The number of edges between two vertices. -/
  edge : quiver.Vertex → quiver.Vertex → ℕ

/-- **Number of arrows of McKay data.** For data $D$ of a McKay graph and vertices $u, w$ of its
quiver, the number of arrows of the quiver from $u$ to $w$.

The Lean form is introduced here.

Source: for the arrows of the McKay graph defined on the repository page `mckay-graph.md` in the
folder `finite-subgroups-and-mckay-graphs` under
`graph/roadmap/GroupTheory/linear-groups/the-special-unitary-group-su-2`, which credits
[A. Aizenbud and I. Entova-Aizenbud, *McKay trees* (§2.3, Definition 2.9, p. 518; see also §1.1,
p. 513)][aizenbud2023mckay] (not read; unverified). -/
def arrowCount {G : Type*} [Group G] [Fintype G] {W : Type*}
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {ρV : Representation ℂ G W} (D : McKayData G W ρV)
    (u w : D.quiver.Vertex) : ℕ :=
  Fintype.card {a : D.quiver.Arrow // D.quiver.source a = u ∧ D.quiver.target a = w}

end

section Construction

variable {G : Type*} [Group G] [Fintype G]

-- The action on column vectors of a homomorphism into `GL_n(ℂ)`, as in the specification.
private noncomputable abbrev linRep {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Representation ℂ G (Fin n → ℂ) :=
  (Units.coeHom _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ρ)

omit [Fintype G] in
private theorem linRep_apply {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : G)
    (v : Fin n → ℂ) : linRep ρ g v = (ρ g : Matrix (Fin n) (Fin n) ℂ).mulVec v := by
  simp [linRep]

omit [Fintype G] in
-- An irreducible homomorphism into `GL_n(ℂ)` acts irreducibly on column vectors.
private theorem isIrreducible_linRep {n : ℕ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ}
    (h : IsIrreducibleRep ρ) : (linRep ρ).IsIrreducible := by
  have : Nontrivial (Fin n → ℂ) := by
    have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
    infer_instance
  refine { exists_pair_ne := ⟨⊥, ⊤, fun hbt => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have := congrArg Subrepresentation.toSubmodule hbt
    exact bot_ne_top this
  · rcases h.2 W.toSubmodule (fun g v hv => by
        rw [← linRep_apply]; exact W.apply_mem_toSubmodule g hv) with hW | hW
    · exact Or.inl (Subrepresentation.toSubmodule_injective hW)
    · exact Or.inr (Subrepresentation.toSubmodule_injective hW)

-- Irreducible homomorphisms into some `GL_n(ℂ)`.
private def Irr (G : Type*) [Group G] : Type _ :=
  Σ n : ℕ, {ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ // IsIrreducibleRep ρ}

-- Equivalence of the actions on column vectors.
private def irrSetoid (G : Type*) [Group G] : Setoid (Irr G) where
  r a b := Nonempty (Representation.Equiv (linRep a.2.1) (linRep b.2.1))
  iseqv := ⟨fun _ => ⟨Representation.Equiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

-- The character pairing `⟨f, h⟩ = |G|⁻¹ ∑_g f g h g⁻¹`, linear in `f`.
private noncomputable def pair (h : G → ℂ) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (Nat.card G : ℂ)⁻¹ * ∑ g, f g * h g⁻¹
  map_add' f f' := by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [Finset.mul_sum, mul_assoc, mul_left_comm]

-- A set of functions on which the pairing is the Kronecker delta is finite.
private theorem finite_of_pair (S : Set (G → ℂ))
    (hS : ∀ f ∈ S, ∀ h ∈ S, pair h f = if f = h then 1 else 0) : S.Finite := by
  classical
  have hli : LinearIndependent ℂ (fun f : S => (f : G → ℂ)) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have := congrArg (pair (i : G → ℂ)) hsum
    rw [map_sum, map_zero] at this
    simp only [map_smul, smul_eq_mul] at this
    rw [Finset.sum_eq_single i] at this
    · simpa [hS _ i.2 _ i.2] using this
    · intro j _ hji
      have hne : (j : G → ℂ) ≠ i := fun h => hji (Subtype.ext h)
      simp [hS _ j.2 _ i.2, hne]
    · intro h; exact absurd hi h
  have := hli.finite
  exact Set.toFinite S

-- The pairing of the characters of two irreducible actions is `1` or `0`, according as the
-- characters agree.
private theorem pair_character (a b : Irr G) :
    pair (linRep b.2.1).character (linRep a.2.1).character =
      if (linRep a.2.1).character = (linRep b.2.1).character then 1 else 0 := by
  have := isIrreducible_linRep a.2.2
  have := isIrreducible_linRep b.2.2
  rw [show pair (linRep b.2.1).character (linRep a.2.1).character =
      CharacterTheory.charInner (linRep a.2.1).character (linRep b.2.1).character from
    (CharacterTheory.charInner_character_eq_sum_inv _ _).symm]
  convert CharacterTheory.charInner_character_eq_ite (linRep a.2.1) (linRep b.2.1)

omit [Fintype G] in
-- There are finitely many classes of irreducible actions: the character of a class determines it,
-- and the characters of irreducible actions are orthonormal, hence linearly independent.
private theorem finite_classes [Finite G] : Finite (Quotient (irrSetoid G)) := by
  classical
  have := Fintype.ofFinite G
  let χ : Quotient (irrSetoid G) → (G → ℂ) :=
    Quotient.lift (fun a : Irr G => (linRep a.2.1).character)
      (fun _ _ ⟨e⟩ => Representation.char_iso e)
  have hinj : Function.Injective χ := by
    intro q₁ q₂ h
    induction q₁ using Quotient.inductionOn
    induction q₂ using Quotient.inductionOn
    rename_i a b
    have := isIrreducible_linRep a.2.2
    have := isIrreducible_linRep b.2.2
    exact Quotient.sound
      ((CharacterTheory.nonempty_equiv_iff_character_eq (linRep b.2.1) (linRep a.2.1)).mpr h.symm)
  have hS : (Set.range χ).Finite := by
    apply finite_of_pair
    rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩
    induction q₁ using Quotient.inductionOn
    induction q₂ using Quotient.inductionOn
    exact pair_character _ _
  have := hS.to_subtype
  exact Finite.of_injective (fun q => (⟨χ q, q, rfl⟩ : Set.range χ))
    (fun _ _ h => hinj (congrArg Subtype.val h))

variable (G) in
-- The classes of irreducible actions, numbered.
private noncomputable def vertexEquiv :
    Quotient (irrSetoid G) ≃ Fin (Nat.card (Quotient (irrSetoid G))) :=
  haveI := finite_classes (G := G)
  Finite.equivFin _

-- A representative of each numbered class.
private noncomputable def rep (v : Fin (Nat.card (Quotient (irrSetoid G)))) : Irr G :=
  ((vertexEquiv G).symm v).out

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

-- The multiplicity of the class `w` in `V ⊗ u`.
private noncomputable def mult (ρV : Representation ℂ G W)
    (u w : Fin (Nat.card (Quotient (irrSetoid G)))) : ℕ :=
  Module.finrank ℂ
    ((linRep (rep w).2.1).IntertwiningMap (Representation.tprod ρV (linRep (rep u).2.1)))

-- The McKay quiver: one arrow from `u` to `w` for each unit of multiplicity.
private noncomputable abbrev quiver (ρV : Representation ℂ G W) : FiniteQuiver where
  Vertex := Fin (Nat.card (Quotient (irrSetoid G)))
  Arrow := Σ u : Fin (Nat.card (Quotient (irrSetoid G))),
    Σ w : Fin (Nat.card (Quotient (irrSetoid G))), Fin (mult ρV u w)
  source a := a.1
  target a := a.2.1

private noncomputable def data (ρV : Representation ℂ G W) : McKayData G W ρV where
  quiver := quiver ρV
  dim v := (rep v).1
  mrep v := (rep v).2.1
  lrep v := linRep (rep v).2.1
  edge u w := mult ρV u w

-- The arrows from `u` to `w` are counted by the multiplicity.
private theorem card_arrows {k : ℕ} (m : Fin k → Fin k → ℕ) (u w : Fin k) :
    Fintype.card {a : Σ u : Fin k, Σ w : Fin k, Fin (m u w) // a.1 = u ∧ a.2.1 = w} =
      m u w := by
  rw [← Fintype.card_fin (m u w)]
  refine Fintype.card_congr
    { toFun := fun a => Fin.cast (congrArg₂ m a.2.1 a.2.2) a.1.2.2
      invFun := fun i => ⟨⟨u, w, i⟩, rfl, rfl⟩
      left_inv := ?_
      right_inv := fun i => rfl }
  rintro ⟨⟨u', w', i⟩, hu, hw⟩
  subst hu hw
  rfl

private theorem arrowCount_data (ρV : Representation ℂ G W) (u w) :
    arrowCount (data ρV) u w = mult ρV u w :=
  card_arrows (mult ρV) u w

end Construction

public section

/-- **McKay graph of a finite-group representation.** Let $G$ be a finite group and $V$ a
finite-dimensional complex representation. The McKay graph of $(G, V)$ is the directed
multigraph, as a `FiniteQuiver`, whose vertices are the isomorphism classes of irreducible
complex representations of $G$: every vertex carries an irreducible representation
(`IsIrreducibleRep`), vertex representations are pairwise non-equivalent, and every
irreducible representation is equivalent to some vertex representation. For vertex
representations $U$ and $W$, the number of arrows from $U$ to $W$ is the multiplicity of $W$
in $V \otimes U$, with $G$ acting on both tensor factors, counted as
$\dim \mathrm{Hom}_G(W, V \otimes U)$ (see
`CharacterTheory.multiplicity_eq_finrank_intertwiningMap`). When the adjacency matrix is
symmetric, the undirected convention keeps that matrix: for distinct vertices $U, W$ the
number of edges between them equals the number of arrows from $U$ to $W$.

Source: A. Aizenbud and I. Entova-Aizenbud, *McKay trees*, Algebraic Combinatorics 6 (2023),
§2.3, Definition 2.9, p. 518; see also §1.1, p. 513,
https://alco.centre-mersenne.org/item/10.5802/alco.270.pdf. -/
noncomputable def mckayGraph (G : Type*) [Group G] [Fintype G] (W : Type*)
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρV : Representation ℂ G W) :
    {D : McKayData G W ρV //
      (∀ v, IsIrreducibleRep (D.mrep v)) ∧
      (∀ v, D.lrep v = (Units.coeHom _).comp
        ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp (D.mrep v))) ∧
      (∀ v w, v ≠ w → ¬Nonempty (Representation.Equiv (D.lrep v) (D.lrep w))) ∧
      (∀ n (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ), IsIrreducibleRep ρ →
        ∃ v, Nonempty (Representation.Equiv
          ((Units.coeHom _).comp
            ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp ρ)) (D.lrep v))) ∧
      (∀ u w, arrowCount D u w = Module.finrank ℂ
        ((D.lrep w).IntertwiningMap (Representation.tprod ρV (D.lrep u)))) ∧
      ((∀ u w, arrowCount D u w = arrowCount D w u) →
        ∀ u w, u ≠ w → D.edge u w = arrowCount D u w)} :=
    ⟨data ρV, fun v => (rep v).2.2, fun _ => rfl,
      fun v w hvw ⟨e⟩ => hvw <| (vertexEquiv G).symm.injective <| by
        have h : (⟦rep v⟧ : Quotient (irrSetoid G)) = ⟦rep w⟧ := Quotient.sound ⟨e⟩
        simpa [rep, Quotient.out_eq] using h,
      fun n ρ hρ => ⟨vertexEquiv G ⟦⟨n, ρ, hρ⟩⟧, by
        obtain ⟨e⟩ := Quotient.mk_out (s := irrSetoid G) ⟨n, ρ, hρ⟩
        have hv : rep (vertexEquiv G ⟦⟨n, ρ, hρ⟩⟧) =
            (⟦⟨n, ρ, hρ⟩⟧ : Quotient (irrSetoid G)).out := by
          simp [rep]
        change Nonempty (Representation.Equiv (linRep ρ)
          (linRep (rep (vertexEquiv G ⟦⟨n, ρ, hρ⟩⟧)).2.1))
        rw [hv]
        exact ⟨e.symm⟩⟩,
      arrowCount_data ρV, fun _ u w _ => (arrowCount_data ρV u w).symm⟩

end

end WantedExt.GroupTheory.McKayGraphWanted
