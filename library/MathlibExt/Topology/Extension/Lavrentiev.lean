/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Extension.LimitLocus
public import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic

/-! # The largest two-sided Lavrentiev extension inside the closures -/

public noncomputable section

open Set Filter Function Topology TopologicalSpace

namespace ExtensionDomain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
local notation "trace(" A "," x ")" => Filter.comap (Subtype.val : A → _) (nhds x)

private lemma relative_delta {U : Set X} (hu : IsGδ U) {T : Set U} (ht : IsGδ T) :
    IsGδ (Subtype.val '' T) := by
  obtain ⟨V, op, rfl⟩ := ht.eq_iInter_nat
  choose W ow eq using fun n ↦ isOpen_induced_iff.mp (op n)
  have e : Subtype.val '' (⋂ n, V n) = U ∩ ⋂ n, W n := by
    ext x; constructor
    · rintro ⟨p, h, rfl⟩; exact ⟨p.prop, mem_iInter.mpr fun n ↦
        (show p ∈ Subtype.val ⁻¹' W n by rw [eq n]; exact mem_iInter.mp h n)⟩
    · rintro ⟨h, m⟩; refine ⟨⟨x, h⟩, mem_iInter.mpr (fun n ↦ ?_), rfl⟩
      rw [← eq n]; exact mem_iInter.mp m n
  rw [e]; exact hu.inter (.iInter_of_isOpen ow)

private lemma round_trip [T2Space X] (e : A ≃ₜ B) {x z : X} {y : Y} (hx : x ∈ closure A)
    (go : Tendsto (fun a : A ↦ (e a).val) trace(A,x) (𝓝 y))
    (back : Tendsto (fun b : B ↦ (e.symm b).val) trace(B,y) (𝓝 z)) : z = x := by
  let := mem_closure_iff_comap_neBot.mp hx
  have go' : Tendsto e trace(A,x) trace(B,y) := tendsto_comap_iff.mpr go
  have comp : Tendsto (Subtype.val : A → X) trace(A,x) (𝓝 z) := by
    simpa [comp_def] using back.comp go'
  exact tendsto_nhds_unique comp tendsto_comap

/-- **The largest two-sided extension inside the closures.**

For a homeomorphism $e:A\to B$ between subspaces of completely metrizable spaces there are
ambient $G_\delta$ sets $A\subseteq P\subseteq\overline A$, $B\subseteq Q\subseteq\overline B$
and a homeomorphism $E:P\to Q$ extending $e$. Its graph consists precisely of the pairs
$(x,y)$ in those closures for which $e(a)\to y$ as $a\to x$ along $A$ and
$e^{-1}(b)\to x$ as $b\to y$ along $B$. Every other homeomorphic extension between sets
inside the two closures is a restriction of $E$, even if its domains were not assumed
$G_\delta$. No separability hypothesis is needed.

Source: The existence of a $G_\delta$ homeomorphic extension in Polish spaces is classical
(Lavrentiev), as stated by C. B. Switzer,
[*Weak Baumgartner Axioms and Universal Spaces*](https://arxiv.org/pdf/2502.10029v2), §1.1,
Fact 1.6(2), p. 4. The marked maximality and two-limit test are derived here. -/
theorem lavrentiev [IsCompletelyMetrizableSpace X] [IsCompletelyMetrizableSpace Y] (e : A ≃ₜ B) :
    ∃ (P : Set X) (Q : Set Y) (aP : A ⊆ P), B ⊆ Q ∧ P ⊆ closure A ∧ Q ⊆ closure B ∧
      IsGδ P ∧ IsGδ Q ∧ ∃ E : P ≃ₜ Q, (∀ a, (E (inclusion aP a)).val = (e a).val) ∧
      (∀ x y, (∃ p : P, p.val = x ∧ (E p).val = y) ↔ x ∈ closure A ∧ y ∈ closure B ∧
        Tendsto (fun a : A ↦ (e a).val) trace(A,x) (𝓝 y) ∧
        Tendsto (fun b : B ↦ (e.symm b).val) trace(B,y) (𝓝 x)) ∧
      ∀ (S : Set X) (T : Set Y) (i : A ⊆ S), B ⊆ T → S ⊆ closure A → T ⊆ closure B →
        ∀ k : S ≃ₜ T, (∀ a, (k (inclusion i a)).val = (e a).val) →
          ∃ j : S ⊆ P, T ⊆ Q ∧ ∀ s, (E (inclusion j s)).val = (k s).val := by
  let f : C(A, Y) := ⟨fun a ↦ (e a).val, continuous_subtype_val.comp e.continuous⟩
  let g : C(B, X) := ⟨fun b ↦ (e.symm b).val, continuous_subtype_val.comp e.symm.continuous⟩
  obtain ⟨af, F, limF, oldF, maxF⟩ := greatest f
  obtain ⟨bg, G, limG, oldG, maxG⟩ := greatest g
  let P := Subtype.val '' (F ⁻¹' locus g); let Q := Subtype.val '' (G ⁻¹' locus f)
  have pf : P ⊆ locus f := fun _ ⟨p, _, eq⟩ ↦ eq ▸ p.prop
  have qg : Q ⊆ locus g := fun _ ⟨p, _, eq⟩ ↦ eq ▸ p.prop
  have fg (p : P) : F (inclusion pf p) ∈ locus g := by
    obtain ⟨x, h, e⟩ := p.prop; rw [show inclusion pf p = x from Subtype.ext e.symm]; exact h
  have gf (q : Q) : G (inclusion qg q) ∈ locus f := by
    obtain ⟨y, h, e⟩ := q.prop; rw [show inclusion qg q = y from Subtype.ext e.symm]; exact h
  have back (p : P) : G ⟨F (inclusion pf p), fg p⟩ = p.val :=
    round_trip e (pf p.prop).1 (limF _) (limG _)
  have forth (q : Q) : F ⟨G (inclusion qg q), gf q⟩ = q.val :=
    round_trip e.symm (qg q.prop).1 (limG _) (limF _)
  let toQ (p : P) : Q :=
    ⟨F (inclusion pf p), ⟨⟨_, fg p⟩,
      (show G ⟨_, fg p⟩ ∈ locus f by rw [back p]; exact pf p.prop), rfl⟩⟩
  let toP (q : Q) : P :=
    ⟨G (inclusion qg q), ⟨⟨_, gf q⟩,
      (show F ⟨_, gf q⟩ ∈ locus g by rw [forth q]; exact qg q.prop), rfl⟩⟩
  let E : P ≃ₜ Q :=
    { toFun := toQ, invFun := toP, left_inv := fun p ↦ Subtype.ext (back p)
      right_inv := fun q ↦ Subtype.ext (forth q)
      continuous_toFun := (F.continuous.comp (continuous_inclusion pf)).subtype_mk _
      continuous_invFun := (G.continuous.comp (continuous_inclusion qg)).subtype_mk _ }
  have aP : A ⊆ P := fun x hx ↦ ⟨inclusion af ⟨x, hx⟩, by
    change F (inclusion af ⟨x, hx⟩) ∈ locus g; rw [oldF]; exact bg (e ⟨x, hx⟩).prop, rfl⟩
  have bQ : B ⊆ Q := fun y hy ↦ ⟨inclusion bg ⟨y, hy⟩, by
    change G (inclusion bg ⟨y, hy⟩) ∈ locus f; rw [oldG]; exact af (e.symm ⟨y, hy⟩).prop, rfl⟩
  have DF := (delta f).2 isClosed_closure.isGδ; have DG := (delta g).2 isClosed_closure.isGδ
  refine ⟨P, Q, aP, bQ, fun x h ↦ (pf h).1, fun y h ↦ (qg h).1,
    relative_delta DF (DG.preimage F.continuous),
    relative_delta DG (DF.preimage G.continuous), E, oldF, ?_, ?_⟩
  · intro x y; constructor
    · rintro ⟨p, rfl, rfl⟩; refine ⟨(pf p.prop).1, (qg (E p).prop).1, limF _, ?_⟩
      exact back p ▸ limG (⟨_, fg p⟩ : locus g)
    · rintro ⟨xc, yc, forward, reverse⟩; let u : locus f := ⟨x, xc, y, forward⟩
      let v : locus g := ⟨y, yc, x, reverse⟩
      let := mem_closure_iff_comap_neBot.mp xc
      have eq : F u = y := tendsto_nhds_unique (limF u) forward
      exact ⟨⟨x, ⟨u, (show F u ∈ locus g by rw [eq]; exact v.prop), rfl⟩⟩, rfl, eq⟩
  · intro S T i j hc hd k old
    let l : C(S, Y) := ⟨fun s ↦ (k s).val, continuous_subtype_val.comp k.continuous⟩
    let r : C(T, X) := ⟨fun t ↦ (k.symm t).val, continuous_subtype_val.comp k.symm.continuous⟩
    have rev (b : B) : r (inclusion j b) = g b := by
      have eq : k (inclusion i (e.symm b)) = inclusion j b := Subtype.ext (by
        simpa using old (e.symm b))
      exact congrArg Subtype.val ((congrArg k.symm eq).symm.trans (k.symm_apply_apply _))
    obtain ⟨u, eu⟩ := maxF i hc l old; obtain ⟨v, ev⟩ := maxG j hd r rev
    have sp : S ⊆ P := fun x hx ↦
      ⟨inclusion u ⟨x, hx⟩, (show F _ ∈ locus g by rw [eu]; exact v (k ⟨x, hx⟩).prop), rfl⟩
    have tq : T ⊆ Q := fun y hy ↦
      ⟨inclusion v ⟨y, hy⟩, (show G _ ∈ locus f by rw [ev]; exact u (k.symm ⟨y, hy⟩).prop), rfl⟩
    exact ⟨sp, tq, eu⟩

end ExtensionDomain
