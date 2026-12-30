/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.SectionPencil
public import MathlibExt.LinearAlgebra.Internal.UniversalBundleObstruction.PencilCritical

@[expose] public noncomputable section

/-!
# Specialisation of the kernel of a pencil
-/

namespace MathlibExt.LinearAlgebra.SectionPencil.Internal

open Module MathlibExt.RingTheory.Specialisation.Internal

universe u
variable {k K V ι : Type u} [Field k] [Field K] [Algebra k K]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] {n : ℕ}
  {P D : Submodule k V} {b c d e : K} {U : Submodule k (Fin n → V × V)}
  {R : Submodule K (Fin n → V × V)}

-- Conditions on a vector in the section space of a sum of pairs.
def ambient (D : Submodule k V) (n : ℕ) :=
  Submodule.pi Set.univ (fun _ : Fin n ↦ D.prod D)

-- The ambient subspace is finite-dimensional.
theorem finite_ambient [FiniteDimensional k D] : FiniteDimensional k (ambient D n) := by
  let f : (ambient D n) →ₗ[k] (Fin n → D × D) :=
    { toFun x i := (⟨(x.val i).1, (x.property i trivial).1⟩, ⟨(x.val i).2,
      (x.property i trivial).2⟩)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact FiniteDimensional.of_injective f (fun x y he ↦ Subtype.ext (funext fun i ↦
    Prod.ext (congrArg (fun z : D × D ↦ z.1.val) (congrFun he i))
      (congrArg (fun z : D × D ↦ z.2.val) (congrFun he i))))

private theorem sum_obstruction (q u v : Fin n → k) (a b : K) (x : V) :
    (∑ i, q i • ((u i • a + v i • b) • x)) =
      ((∑ i, q i * u i) • a + (∑ i, q i * v i) • b) • x := by
  simp only [Finset.sum_smul, add_smul, Finset.sum_add_distrib, smul_add, ← smul_assoc,
    smul_eq_mul]

variable [FiniteDimensional K V] [FiniteDimensional k U] [FiniteDimensional k P] [IsAlgClosed k]

-- Independent obstruction classes force the two output weights into the multiplicity space.
private theorem Tight.obstruct (t : Tight P b U R) (h : Pencil P D b c d e)
    (E : P →ₗ[k] (Fin n → V × V)) (hE : ∀ v, E v ∈ ambient D n)
    (F : V →ₗ[K] (Fin n → V × V)) (hF : ∀ v : P, E v - F v.val ∈ R)
    (u v : Fin n → k) (he : ∀ x : P, ∀ i, (E x i).1 + b • (E x i).2 =
      (u i • (c*d) + v i • (c*e)) • x.val) :
    u ∈ directions P U (special b) ∧ v ∈ directions P U (special b) := by
  let W := directions P U (special b)
  suffices ∀ q : Fin n → k, (∀ w ∈ W, ∑ i, q i * w i = 0) →
      (∑ i, q i * u i) = 0 ∧ (∑ i, q i * v i) = 0 from
    ⟨mem_of_dot (fun q hq ↦ (this q hq).1), mem_of_dot (fun q hq ↦ (this q hq).2)⟩
  intro q hq
  let G := (contract K q).comp F
  have hg (x : P) : G x.val = ∑ i, q i • E x i := by
    have hz := t.contract_eq_zero q hq (hF x)
    rw [LinearMap.mem_ker, map_sub] at hz
    exact (sub_eq_zero.mp hz).symm
  apply h.obstruction ((LinearMap.fst K V V).comp G) ((LinearMap.snd K V V).comp G)
  · intro x hx
    change G x ∈ D.prod D
    rw [hg ⟨x, hx⟩]
    exact (D.prod D).sum_mem fun i _ ↦ (D.prod D).smul_mem _ (hE ⟨x, hx⟩ i trivial)
  · intro x hx
    change (G x).1 + b • (G x).2 = _
    rw [hg ⟨x, hx⟩, Prod.fst_sum, Prod.snd_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← sum_obstruction]
    apply Finset.sum_congr rfl
    intro i _
    rw [← he ⟨x, hx⟩ i, Prod.smul_fst, Prod.smul_snd, smul_add, smul_comm b (q i)]

variable [FiniteDimensional k D]

omit [FiniteDimensional K V] [FiniteDimensional k P] [IsAlgClosed k] [FiniteDimensional k D] in
private theorem graph_of_eq (h : Pencil P D b c d e) {x : Fin n → V × V} (hx : x ∈ ambient D n)
    (he : ∀ i, (x i).1 + b • (x i).2 = 0) (i : Fin n) : x i ∈ graphSpace P b := by
  refine mem_graphSpace.mpr ⟨h.ker _ (hx i trivial).2 ?_, he i⟩
  rw [show b • (x i).2 = -(x i).1 from eq_neg_of_add_eq_zero_right (he i)]
  exact D.neg_mem (hx i trivial).1

-- A degeneration of a pencil controlled by two endomorphisms of the multiplicity space.
structure Degeneration (L : ScalarLimit k ι) (P D : Submodule k V) (b c d e : K)
    (A B : (Fin n → k) →ₗ[k] (Fin n → k)) (a : ι → k)
    (J : ι → (Fin n → k) →ₗ[k] V →ₗ[K] (Fin n → V × V))
    (S : ι → Submodule k (Fin n → V × V)) : Prop where
  small : L.lim a 0
  ne : ∀ i, a i ≠ 0
  bounded : ∀ i, S i ≤ ambient D n
  columns : ∀ i w, ∀ x : P, J i w x.val ∈ ambient D n
  tends : ∀ v w, L.Tends v w → ∀ x : P,
    L.Tends (fun i ↦ J i (v i) x.val) (special b w x.val)
  kernel : ∀ y ∈ L.limit S, ∀ j, (y j).1 + b • (y j).2 = 0
  equation : ∀ (v : ι → Fin n → k) w, L.Tends (fun i ↦ a i • v i) w → ∀ x : P,
    ∀ (f : ι → Fin n → V × V) y, L.Tends f y → (∀ i, f i + J i (v i) x.val ∈ S i) →
    ∀ j, (y j).1 + b • (y j).2 = (A w j • (c*d) + B w j • (c*e)) • x.val

variable {L : ScalarLimit k ι} {A B : (Fin n → k) →ₗ[k] (Fin n → k)} {a : ι → k}
  {J : ι → (Fin n → k) →ₗ[k] V →ₗ[K] (Fin n → V × V)}
  {S : ι → Submodule k (Fin n → V × V)}

omit [FiniteDimensional K V] [IsAlgClosed k] [FiniteDimensional k D] [FiniteDimensional k P] in
private theorem Degeneration.dir (h : Degeneration L P D b c d e A B a J S)
    (E : P →ₗ[k] (Fin n → V × V)) (w : Fin n → k) (he : (E, w) ∈ displacements L P S J a) :
    w ∈ directions P (L.limit S) (special b) := by
  obtain ⟨v, F, hv, hF, hmem⟩ := displacements_mem he
  intro x
  have ht := (ScalarLimit.Tends.smul h.small (hF x)).add (h.tends _ _ hv x)
  rw [zero_smul, zero_add] at ht
  refine ⟨_, fun i ↦ ?_, ht⟩
  have h1 := (S i).smul_mem (a i) (hmem i x)
  rw [map_smul (J i), LinearMap.smul_apply, ← smul_add]
  exact h1

omit [FiniteDimensional K V] [IsAlgClosed k] [FiniteDimensional k D] [FiniteDimensional k P] in
private theorem Degeneration.displacement (h : Degeneration L P D b c d e A B a J S)
    (p : Pencil P D b c d e) (E : P →ₗ[k] (Fin n → V × V)) (w : Fin n → k)
    (he : (E, w) ∈ displacements L P S J a) :
    (∀ x, E x ∈ ambient D n) ∧
    (∀ x : P, ∀ j, (E x j).1 + b • (E x j).2 = (A w j • (c*d) + B w j • (c*e)) • x.val) ∧
    ∃ F : V →ₗ[K] (Fin n → V × V), ∀ x : P,
      E x - F x.val ∈ L.limitK (fun i ↦ Submodule.span K (S i : Set (Fin n → V × V))) := by
  obtain ⟨v, G, hv, hG, hmem⟩ := displacements_mem he
  refine ⟨fun x ↦ (hG x).mem (fun i ↦ ?_), fun x ↦ h.equation _ _ hv x _ _ (hG x)
    (fun i ↦ hmem i x), ?_⟩
  · have h1 := (ambient D n).sub_mem (h.bounded i (hmem i x)) (h.columns i (v i) x)
    rwa [add_sub_cancel_right] at h1
  · exact exists_extension_mod_limit L P p.stable.full _ (fun i ↦ J i (v i)) E
      (fun x ↦ ⟨_, fun i ↦ Submodule.subset_span (hmem i x), hG x⟩)

-- Let `k` be algebraically closed, `V` finite-dimensional over `K` and `P`, `D` finite-dimensional
-- over `k` with a `Pencil P D b c d e`. In a degeneration with operators `A` and `B` on `kⁿ`,
-- suppose that all the subspaces `S i` have the same dimension `m` over `k` and `K`-spans of the
-- same dimension `s`, with `0 < s < n · dim_K V` and `dim_k P · s ≤ dim_K V · m`. Then `A` and `B`
-- have a common invariant subspace other than `0` and `kⁿ`.
theorem Degeneration.invariant (h : Degeneration L P D b c d e A B a J S)
    (p : Pencil P D b c d e) {s m : ℕ} (hs : 0 < s) (hs' : s < n * finrank K V)
    (hr : ∀ i, Set.finrank K (SetLike.coe (S i)) = s) (hm : ∀ i, finrank k (S i) = m)
    (hbad : finrank k P * s ≤ finrank K V * m) :
    ∃ W : Submodule k (Fin n → k), W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ w ∈ W, A w ∈ W ∧ B w ∈ W := by
  let X := L.limit S
  let Y := L.limitK (fun i ↦ Submodule.span K (S i : Set (Fin n → V × V)))
  have hd : FiniteDimensional k (ambient D n) := finite_ambient
  have : FiniteDimensional k X := Submodule.finiteDimensional_of_le (L.limit_le h.bounded)
  have hk : m ≤ finrank k X := L.le_finrank_limit h.bounded m (fun i ↦ (hm i).ge)
  have hK : finrank K Y ≤ s := L.finrank_limitK_le s (fun i ↦ (hr i).le)
  have t : Tight P b X Y :=
    { stable := p.stable
      graph := fun x hx ↦ graph_of_eq p (L.limit_le h.bounded hx) (h.kernel _ hx)
      incl := by
        rintro _ ⟨f, hf, ht⟩
        exact ⟨f, fun i ↦ Submodule.subset_span (hf i), ht⟩
      dim := (Nat.mul_le_mul_left _ hK).trans (hbad.trans (Nat.mul_le_mul_left _ hk)) }
  have hx : X ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hk
    have hpos := (Nat.mul_pos p.stable.pos hs).trans_le hbad
    rw [Nat.eq_zero_of_le_zero hk, mul_zero] at hpos
    exact hpos.false
  have hdim (i) : finrank k X ≤ finrank k (S i) := by
    rw [hm]
    exact Nat.le_of_mul_le_mul_left ((t.copies.bound t.stable).trans
      ((Nat.mul_le_mul_left _ hK).trans hbad)) (Nat.pos_of_mul_pos_left (lt_trans hs hs'))
  let W := directions P X (special b) (N := Fin n → k)
  refine ⟨W, t.directions_ne_bot hx, t.directions_ne_top (hK.trans_lt hs'), fun w hw ↦ ?_⟩
  have hvert : ∀ E, (E, 0) ∈ displacements L P S J a →
      ∃ u : Fin n → k, ∀ x : P, E x + special b u x.val ∈ X := by
    intro E hE
    obtain ⟨he, heq, F, hF⟩ := h.displacement p E 0 hE
    exact t.vertical E (fun x ↦ graph_of_eq p (he x) (fun j ↦ by simpa using heq x j)) F hF
  obtain ⟨E, hE⟩ := directions_lift L S _ h.bounded J (special b) h.columns a h.ne hdim h.dir
    hvert w hw
  obtain ⟨he, heq, F, hF⟩ := h.displacement p E w hE
  exact t.obstruct p E he F hF _ _ heq

end MathlibExt.LinearAlgebra.SectionPencil.Internal
