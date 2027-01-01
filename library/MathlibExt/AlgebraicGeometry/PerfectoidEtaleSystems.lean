/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidEtaleNeighborhoods
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleAgreement
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleFibreProducts
import MathlibExt.AlgebraicGeometry.PerfectoidEtaleRoots
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Small systems of étale neighbourhoods

Étale neighbourhoods contain a small cofiltered system closed under the refinements which make
functions integral or invertible and which define idempotents and separable roots.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory
open AffinePerfectoidVSite

variable {p : ℕ} [Fact p.Prime]

variable {Q P : Affine p} {g : Q ⟶ P}

private def stage {E : Type 1} (K : E → E → Type) (out : ∀ a b, K a b → E) (x : E) :
    ℕ → Σ J : Type, J → E
  | 0 => ⟨Unit, fun _ ↦ x⟩
  | n + 1 => ⟨(stage K out x n).1 ⊕ Σ i j, K ((stage K out x n).2 i) ((stage K out x n).2 j),
      Sum.elim (stage K out x n).2 fun k ↦ out _ _ k.2.2⟩

-- A small family closed under small families of binary operations.
private theorem exists_small_closed {E : Type 1} (K : E → E → Type) (out : ∀ a b, K a b → E)
    (x : E) :
    ∃ (J : Type) (v : J → E), Nonempty J ∧ ∀ i j (k : K (v i) (v j)), ∃ l, v l = out _ _ k := by
  have mono (n m : ℕ) (i : (stage K out x n).1) :
      ∃ i' : (stage K out x (n + m)).1, (stage K out x (n + m)).2 i' = (stage K out x n).2 i := by
    induction m with
    | zero => exact ⟨i, rfl⟩
    | succ m ih =>
      obtain ⟨i', hi'⟩ := ih
      exact ⟨Sum.inl i', hi'⟩
  refine ⟨Σ n, (stage K out x n).1, fun i ↦ (stage K out x i.1).2 i.2, ⟨⟨0, ()⟩⟩, ?_⟩
  rintro ⟨n, i⟩ ⟨m, j⟩ k
  obtain ⟨i', hi'⟩ := mono n m i
  obtain ⟨j', hj'⟩ := mono m n j
  have key : ∀ (N : ℕ) (a b : (stage K out x N).1) (e e' : E)
      (_ : (stage K out x N).2 a = e) (_ : (stage K out x N).2 b = e') (k : K e e'),
      ∃ l : Σ n, (stage K out x n).1, (stage K out x l.1).2 l.2 = out e e' k := by
    rintro N a b _ _ rfl rfl k
    exact ⟨⟨N + 1, Sum.inr ⟨a, b, k⟩⟩, rfl⟩
  have hj'' : ∃ b : (stage K out x (n + m)).1,
      (stage K out x (n + m)).2 b = (stage K out x m).2 j := by
    rw [Nat.add_comm]
    exact ⟨j', hj'⟩
  obtain ⟨b, hb⟩ := hj''
  exact key (n + m) i' b _ _ hi' hb k

-- There is a small cofiltered system in which integrality and invertibility on `Q` hold after a
-- refinement. It reaches every idempotent of `Q`, and the extension by zero of every root of a
-- monic polynomial over `P` on a clopen part where the discriminant is invertible.
/-- A small cofiltered system of étale neighbourhoods captures integrality, units and roots. -/
theorem EtaleNbhd.exists_small_system (g : Q ⟶ P) : ∃ (J : Type) (V : J → EtaleNbhd g),
    IsCofiltered (InducedCategory (EtaleNbhd g) V) ∧
    (∀ (i : J) (a : (V i).space.ring), (V i).point.hom a ∈ Q.plus →
      ∃ (k : J) (c : V k ⟶ V i), c.hom.hom a ∈ (V k).space.plus) ∧
    (∀ (i : J) (a : (V i).space.ring), IsUnit ((V i).point.hom a) →
      ∃ (k : J) (c : V k ⟶ V i), IsUnit (c.hom.hom a)) ∧
    (∀ e : Q.ring, e * e = e → ∃ (i : J) (a : (V i).space.ring), (V i).point.hom a = e) ∧
    ∀ (f : Polynomial P.ring) (e r : Q.ring), f.Monic → e * e = e →
      e * (f.map g.hom).eval r = 0 → (∃ u, g.hom f.discr * u = e) →
      ∃ (i : J) (a : (V i).space.ring), (V i).point.hom a = e * r := by
  let K (V W : EtaleNbhd g) : Type := Unit ⊕ ((V ⟶ W) × (V ⟶ W)) ⊕
    {a : V.space.ring // V.point.hom a ∈ Q.plus} ⊕ {a : V.space.ring // IsUnit (V.point.hom a)} ⊕
    {e : Q.ring // e * e = e} ⊕ {t : Polynomial P.ring × Q.ring × Q.ring // t.1.Monic ∧
      t.2.1 * t.2.1 = t.2.1 ∧ t.2.1 * (t.1.map g.hom).eval t.2.2 = 0 ∧
      ∃ u, g.hom t.1.discr * u = t.2.1}
  let out (V W : EtaleNbhd g) : K V W → EtaleNbhd g := Sum.elim
    (fun _ ↦ (exists_common V W).choose) (Sum.elim
    (fun t ↦ (exists_equalizer t.1 t.2).choose) (Sum.elim
    (fun t ↦ (exists_plus V t.1 t.2).choose) (Sum.elim
    (fun t ↦ (exists_isUnit V t.1 t.2).choose) (Sum.elim
    (fun t ↦ (exists_idempotent t.1 t.2).choose)
    (fun t ↦ (exists_root t.1.1 t.2.1 t.1.2.1 t.1.2.2 t.2.2.1 t.2.2.2.1 t.2.2.2.2).choose)))))
  let x : EtaleNbhd g := (exists_idempotent (g := g) (0 : Q.ring) (mul_zero 0)).choose
  obtain ⟨J, V, ⟨i₀⟩, h⟩ := exists_small_closed K out x
  refine ⟨J, V, ?_, fun i a ha ↦ ?_, fun i a ha ↦ ?_, fun e he ↦ ?_, fun f e r hf he hr hd ↦ ?_⟩
  · have : Nonempty (InducedCategory (EtaleNbhd g) V) := ⟨i₀⟩
    refine { cone_objs := fun i j ↦ ?_, cone_maps := fun i j a b ↦ ?_ }
    · obtain ⟨l, hl⟩ := h _ _ (Sum.inl () : K (V i) (V j))
      obtain ⟨⟨a⟩, ⟨b⟩⟩ := (exists_common (V i) (V j)).choose_spec
      exact ⟨l, ⟨eqToHom hl ≫ a⟩, ⟨eqToHom hl ≫ b⟩, trivial⟩
    · obtain ⟨l, hl⟩ := h _ _ (Sum.inr (Sum.inl (a.hom, b.hom)) : K (V i) (V j))
      have h' : ∃ c : (exists_equalizer a.hom b.hom).choose ⟶ V i, c ≫ a.hom = c ≫ b.hom :=
        (exists_equalizer a.hom b.hom).choose_spec
      change V l = _ at hl
      obtain ⟨c, hc⟩ : ∃ c : V l ⟶ V i, c ≫ a.hom = c ≫ b.hom := hl ▸ h'
      exact ⟨l, ⟨c⟩, InducedCategory.hom_ext hc⟩
  · obtain ⟨l, hl⟩ := h i i (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩)))
    obtain ⟨c, hc⟩ := (exists_plus (V i) a ha).choose_spec
    exact ⟨l, eqToHom hl ≫ c, (eqToHom hl).hom.plus _ hc⟩
  · obtain ⟨l, hl⟩ := h i i (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩))))
    obtain ⟨c, hc⟩ := (exists_isUnit (V i) a ha).choose_spec
    exact ⟨l, eqToHom hl ≫ c, hc.map (eqToHom hl).hom.hom⟩
  · obtain ⟨l, hl⟩ := h i₀ i₀ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e, he⟩)))))
    have : ∃ a : (exists_idempotent (g := g) e he).choose.space.ring, _ :=
      (exists_idempotent (g := g) e he).choose_spec
    change V l = _ at hl
    exact ⟨l, hl ▸ this⟩
  · obtain ⟨l, hl⟩ := h i₀ i₀
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(f, e, r), hf, he, hr, hd⟩)))))
    have : ∃ a : (exists_root (g := g) f hf e r he hr hd).choose.space.ring, _ :=
      (exists_root (g := g) f hf e r he hr hd).choose_spec
    change V l = _ at hl
    exact ⟨l, hl ▸ this⟩

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
