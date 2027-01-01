/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony.Binary
public import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony.Costs

/-!
# Integer Sankoff scores for a switching

The minimum over binary labelings agrees with the minimum over assignments to the original
vertex names. Only edges in the suppressed tree receive the substitution cost.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open Finset Binary

variable {V X A : Type} [Fintype V] [DecidableEq V] [DecidableEq A]
  (G : Digraph V) [DecidableRel G.Adj] (r : V) (hd : G.IsAcyclic) (leaf : X ≃ ↥G.leaves)

/-- The binary representation of the suppressed switching at one integer cost table. -/
noncomputable def encodeTree (D : A → A → ℕ) (obs : X → A) (s : Switch G r) : Code A :=
  let p := parent G r s
  let B := retained r p
  fold r (jump r p (level G hd) B) (level G hd) D B
    (fun v => marker (defaultState leaf r hd obs) (pin leaf obs v))

omit [DecidableEq A] in
/-- Sum over retained children by `Finset.sum_image`. The child identifies its arc. -/
private theorem encode_charge (D : A → A → ℕ) (s : Switch G r) (f : V → A) :
    charge D (displayed r G hd s) f =
      ∑ v ∈ retained r (parent G r s),
        D (f (jump r (parent G r s) (level G hd) (retained r (parent G r s)) v)) (f v) := by
  unfold charge displayed arcs
  exact sum_image fun _ _ _ _ h => congrArg Prod.snd h

omit [DecidableEq A] in
private theorem pin_ok (obs : X → A) (f : V → A) (hf : Fits leaf obs f) (v : V) (a : A)
    (ha : pin leaf obs v = some a) : f v = a := by
  unfold pin at ha
  split at ha
  next hv =>
    have h := hf (leaf.symm ⟨v, hv⟩)
    simpa [Option.some.inj ha] using h
  next => contradiction

/-- For a switching on a finite acyclic digraph with a leaf bijection, the finite costs
realized at root state `a` in the binary tree are exactly the integer costs of assignments
extending the site and placing `a` at the root. -/
theorem encodeTree_iff (D : A → A → ℕ) (obs : X → A) (s : Switch G r) (a : A) (c : ℕ) :
    Realizes (encodeTree G r hd leaf D obs s) a c ↔
      ∃ f, f r = a ∧ Fits leaf obs f ∧ charge D (displayed r G hd s) f = c := by
  let B := retained r (parent G r s)
  have ht := jump_ranked r (parent G r s) (level G hd) (fun _ => parent_lt G r hd s)
    B (by simp [B, retained])
  rw [encodeTree, fold_iff _ _ _ _ _ ht]
  constructor
  · rintro ⟨f, w, hr, hv, hc⟩
    have hm (v) (h : v ∈ insert r B) := (marker_iff _ _ _ _).mp (hv v h)
    refine ⟨f, hr, ?_, ?_⟩
    · intro x
      exact (hm (leaf x).val (leaf_retained r G hd s (leaf x))).1 _
        (by simp [pin, (leaf x).property])
    · have hz : ∑ v ∈ insert r B, w v = 0 := sum_eq_zero fun v h => (hm v h).2
      rw [encode_charge, hc, hz, zero_add]
  · rintro ⟨f, hr, hf, hc⟩
    refine ⟨f, fun _ => 0, hr, fun v _ => (marker_iff _ _ _ _).mpr ⟨pin_ok G leaf obs f hf v, rfl⟩,
      ?_⟩
    rw [← hc, encode_charge, sum_const_zero, zero_add]

variable [Fintype A]

/-- Minimum over the states of the binary root, retaining infinity. -/
def optimum (t : Code A) : WithTop ℕ := univ.inf (sankoff id t)

/-- For a finite alphabet and a switching on a finite acyclic digraph with bijectively
labelled leaves, the integer Sankoff optimum is finite and equals the cost of an assignment
minimizing the sum over the displayed arcs among all extensions of the site.
The reverse direction uses `exists_edgeCost_eq_sankoff`. -/
theorem optimum_spec (D : A → A → ℕ) (obs : X → A) (s : Switch G r) :
    ∃ f, Fits leaf obs f ∧
      optimum (encodeTree G r hd leaf D obs s) = (charge D (displayed r G hd s) f : ℕ) ∧
      ∀ g, Fits leaf obs g → charge D (displayed r G hd s) f ≤ charge D (displayed r G hd s) g := by
  let t := encodeTree G r hd leaf D obs s
  let T := displayed r G hd s
  have bound (g) (hg : Fits leaf obs g) : optimum t ≤ (charge D T g : ℕ) := by
    obtain ⟨z, hz, he⟩ := (encodeTree_iff G r hd leaf D obs s (g r) (charge D T g)).mpr
      ⟨g, rfl, hg, rfl⟩
    exact (inf_le (f := sankoff id t) (mem_univ (g r))).trans
      ((sankoff_le_edgeCost id t (g r) z hz).trans_eq he)
  obtain ⟨g, hg⟩ := fits_exists leaf r hd obs
  obtain ⟨a, _, ha⟩ := univ.exists_mem_eq_inf (univ_nonempty_iff.mpr ⟨g r⟩) (sankoff id t)
  have h : sankoff id t a ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (ha.symm.trans_le (bound g hg))
  obtain ⟨z, hz, he⟩ := exists_edgeCost_eq_sankoff id t a h
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp h
  obtain ⟨f, _, hf, hf'⟩ := (encodeTree_iff G r hd leaf D obs s a c).mp
    ⟨z, hz, he.trans hc.symm⟩
  have hmin : optimum t = (charge D T f : ℕ) := by rw [hf']; exact ha.trans hc.symm
  exact ⟨f, hf, hmin, fun v hv => WithTop.coe_le_coe.mp (hmin.symm.trans_le (bound v hv))⟩

end Cslib.Bioinformatics.Phylogenetics.Parsimony
