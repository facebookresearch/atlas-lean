/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.BrauerCut
public import MathlibExt.GroupTheory.GlaubermanZStar.PrincipalCharacters
import MathlibExt.GroupTheory.ClassSumBasis

/-!
# Principal idempotents of subgroups in a common group algebra

Embedding subgroup algebras permits coefficient projections for different subgroups to be
compared without changing the ambient coefficient functions. A central element in the
smaller algebra is characterized by its support and its conjugation invariance there.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open MonoidAlgebra Subgroup

variable {G k : Type*} [Group G] [Field k]

/-- **Center supported on a subgroup.** For a subgroup $H$ of $G$, this is the condition on
$a\in k[G]$ that its coefficients vanish outside $H$ and are invariant under conjugation by
$H$. Equivalently $a$ is the image of an element of $Z(k[H])$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, (13.1) and Proposition 13.2)][dade1971blocknotes]. -/
@[expose] public def InSubgroupCenter (H : Subgroup G) (a : MonoidAlgebra k G) : Prop :=
  (∀ x ∉ H, a.coeff x = 0) ∧ ∀ h ∈ H, ∀ x, a.coeff (MulAut.conj h x) = a.coeff x

private noncomputable abbrev emb (H : Subgroup G) := mapDomainAlgHom k k H.subtype

private theorem emb_at (H : Subgroup G) (a : MonoidAlgebra k H) (x : H) :
    (emb H a).coeff x.val = a.coeff x :=
  Finsupp.mapDomain_apply_of_injective H.subtype_injective _ _

private theorem emb_out (H : Subgroup G) (a : MonoidAlgebra k H) {x : G} (hx : x ∉ H) :
    (emb H a).coeff x = 0 := Finsupp.mapDomain_of_notMem_range a.coeff x
      (fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property))

private theorem emb_center (H : Subgroup G) (v : Subalgebra.center k (MonoidAlgebra k H)) :
    InSubgroupCenter H (emb H v.val) := by
  refine ⟨fun _ hx ↦ emb_out H v.val hx, fun h hh x ↦ ?_⟩
  by_cases hx : x ∈ H
  · let y : H := ⟨x, hx⟩
    let h' : H := ⟨h, hh⟩
    rw [show MulAut.conj h x = (MulAut.conj h' y).val from rfl,
      show x = y.val from rfl, emb_at, emb_at]
    exact (mem_center_iff_isClassFunction _).mp v.property y h'
  · rw [emb_out H _ hx, emb_out]
    exact fun hm ↦ hx (((mem_normalizer_iff.mp (le_normalizer hh)) x).mpr hm)

private theorem realize_center {H : Subgroup G} {v : MonoidAlgebra k G}
    (hv : InSubgroupCenter H v) :
    ∃ w : Subalgebra.center k (MonoidAlgebra k H), emb H w.val = v := by
  let w := comapDomain H.subtype H.subtype_injective v
  have hcent : w ∈ Subalgebra.center k (MonoidAlgebra k H) :=
    (mem_center_iff_isClassFunction _).mpr fun x h ↦ hv.2 h.val h.property x.val
  refine ⟨⟨w, hcent⟩, ?_⟩
  ext x
  by_cases h : x ∈ H
  · exact emb_at H w ⟨x, h⟩
  · exact (emb_out H w h).trans (hv.1 x h).symm

/-- **Commutation inside the embedded center.** For $H\le G$, two elements of $k[G]$ supported
on $H$ and invariant under its conjugation commute with each other.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.5))][dade1971blocknotes]. -/
public theorem InSubgroupCenter.commute {H : Subgroup G} {a b : MonoidAlgebra k G}
    (ha : InSubgroupCenter H a) (hb : InSubgroupCenter H b) : Commute a b := by
  obtain ⟨v, rfl⟩ := realize_center ha
  obtain ⟨w, rfl⟩ := realize_center hb
  exact (show Commute v.val w.val from Subalgebra.mem_center_iff.mp w.property _).map (emb H)

/-- **Powers remain in the embedded center.** If $a\in k[G]$ is supported on $H$ and
invariant under conjugation by $H$, so is $a^n$ for every nonnegative integer $n$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.5))][dade1971blocknotes]. -/
public theorem InSubgroupCenter.pow {H : Subgroup G} {a : MonoidAlgebra k G}
    (ha : InSubgroupCenter H a) (n : ℕ) : InSubgroupCenter H (a ^ n) := by
  obtain ⟨u, rfl⟩ := realize_center ha
  simpa only [Subalgebra.coe_pow, map_pow] using emb_center H (u ^ n)

/-- **Differences remain in the embedded center.** If two elements of $k[G]$ are supported on
$H$ and invariant under conjugation by $H$, their difference has the same two properties.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§11, (11.5))][dade1971blocknotes]. -/
public theorem InSubgroupCenter.sub {H : Subgroup G} {a b : MonoidAlgebra k G}
    (ha : InSubgroupCenter H a) (hb : InSubgroupCenter H b) : InSubgroupCenter H (a - b) := by
  obtain ⟨u, rfl⟩ := realize_center ha
  obtain ⟨v, rfl⟩ := realize_center hb
  simpa only [Subalgebra.coe_sub, map_sub] using emb_center H (u - v)

/-- **Principal idempotent of an embedded subgroup algebra.** For $H\le G$ finite, this is
the image in $k[G]$ of the least central idempotent of augmentation one in $k[H]$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, (13.7) and (13.14))][dade1971blocknotes]. -/
@[expose] public noncomputable def subgroupPrincipal (k : Type*) [Field k] (H : Subgroup G)
    [Finite H] : MonoidAlgebra k G := mapDomainAlgHom k k H.subtype (principalIdempotent k H).val

private theorem aug_emb (H : Subgroup G) (a : MonoidAlgebra k H) :
    lift k k G 1 (emb H a) = lift k k H 1 a := by
  induction a using MonoidAlgebra.induction_on with
  | of h => simp [emb, of_apply, mapDomainAlgHom]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, map_smul, hx]

/-- **Least normalized idempotent in an embedded center.** For a finite subgroup $H\le G$,
its principal idempotent $e$ lies in the embedded center, satisfies $e^2=e$ and has
augmentation one. Every idempotent $d$ in that embedded center of augmentation one satisfies
$ed=e$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, principal idempotents in (13.7), (13.14))][dade1971blocknotes]. -/
public theorem subgroupPrincipal_spec (k : Type*) [Field k] (H : Subgroup G) [Finite H] :
    InSubgroupCenter H (subgroupPrincipal k H) ∧ IsIdempotentElem (subgroupPrincipal k H) ∧
      lift k k G 1 (subgroupPrincipal k H) = 1 ∧ ∀ a : MonoidAlgebra k G, InSubgroupCenter H a →
        IsIdempotentElem a → lift k k G 1 a = 1 →
        subgroupPrincipal k H * a = subgroupPrincipal k H := by
  let e := principalIdempotent k H
  obtain ⟨he, haug, hleast⟩ := principal_spec k H
  have hf : Function.Injective (emb (k := k) H) := mapDomain_injective H.subtype_injective
  refine ⟨emb_center H e, ?_, (aug_emb H e.val).trans haug, fun a ha hda hfa ↦ ?_⟩
  · change emb H e.val * emb H e.val = emb H e.val
    rw [← map_mul]
    exact congrArg (emb H) (congrArg Subtype.val he.eq)
  · obtain ⟨w, rfl⟩ := realize_center ha
    have hw : IsIdempotentElem w := by
      apply Subtype.ext
      change w.val * w.val = w.val
      apply hf
      rw [map_mul, hda.eq]
    have hew := hleast w hw ((aug_emb H w.val).symm.trans hfa)
    change emb H e.val * emb H w.val = emb H e.val
    rw [← map_mul]
    exact congrArg (emb H) (congrArg Subtype.val hew)

private theorem move_augmentation (g : G) (v : MonoidAlgebra k G) :
    lift k k G 1 (domCongr k k (MulAut.conj g) v) = lift k k G 1 v := by
  induction v using MonoidAlgebra.induction_on with
  | of x => simp [of_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, map_smul, hx]

private theorem move_center {H : Subgroup G} {v : MonoidAlgebra k G} (hv : InSubgroupCenter H v)
    {g : G} (hg : g ∈ normalizer H) : InSubgroupCenter H (domCongr k k (MulAut.conj g) v) := by
  let σ := (MulAut.conj g).symm
  have hmem (x : G) : σ x ∈ H ↔ x ∈ H := (mem_normalizer_iff''.mp hg x).symm
  refine ⟨fun x hx ↦ ?_, fun h hh x ↦ ?_⟩
  · rw [coeff_domCongr]
    exact hv.1 _ (hx ∘ (hmem x).mp)
  · simp only [coeff_domCongr]
    change v.coeff (σ (h * x * h⁻¹)) = v.coeff (σ x)
    rw [σ.map_mul, σ.map_mul, σ.map_inv]
    exact hv.2 _ ((hmem h).mpr hh) _

/-- **Normalizer invariance of the principal idempotent.** For a finite subgroup $H\le G$,
its principal idempotent in $k[G]$ is fixed by conjugation by every element of $N_G(H)$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, proof of Theorem 13.27)][dade1971blocknotes]. -/
public theorem subgroupPrincipal_conj (k : Type*) [Field k] (H : Subgroup G) [Finite H]
    {g : G} (hg : g ∈ normalizer H) : domCongr k k (MulAut.conj g) (subgroupPrincipal k H) =
      subgroupPrincipal k H := by
  let e := subgroupPrincipal k H
  let σ := domCongr k k (MulAut.conj g)
  obtain ⟨hc, he, ha, hmin⟩ := subgroupPrincipal_spec k H
  have hle (a : G) (h : a ∈ normalizer H) : e * domCongr k k (MulAut.conj a) e = e := by
    apply hmin _ (move_center hc h)
    · exact he.map _
    · exact (move_augmentation a e).trans ha
  have h1 := hle g hg
  have h2 := congrArg σ (hle g⁻¹ ((normalizer (H : Set G)).inv_mem hg))
  have hback : σ (domCongr k k (MulAut.conj g⁻¹) e) = e := by
    change ((domCongrAut (R := k) (A := k)).comp MulAut.conj g *
      (domCongrAut (R := k) (A := k)).comp MulAut.conj g⁻¹) e = e
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [map_mul, hback] at h2
  have hcomm := (realize_center (move_center hc hg))
  obtain ⟨w, hw⟩ := hcomm
  have hc' := Subalgebra.mem_center_iff.mp w.property (principalIdempotent k H).val
  have hh := congrArg (emb H) hc'
  simp only [map_mul, hw] at hh
  exact h2.symm.trans (hh.symm.trans h1)

end MathlibExt.GroupTheory.GlaubermanZStar
