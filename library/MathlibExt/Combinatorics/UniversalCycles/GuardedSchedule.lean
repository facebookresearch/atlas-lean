/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card

/-!
# Constructing successive cut witnesses with one generation of live damage
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Executing simultaneous cuts with one protected future level.** Give each batch an inhabited
certificate type and a child contained in its full region. Full regions are disjoint at each
stage. For each next batch $i$ there is a parent $p$ whose child contains its full region and
whose cap satisfies $b_i+c_p\le t_i$. Each region two stages later is disjoint from, or inside
the deep region of, the earlier batch. Original missing $r$-degrees are at most $b_i$, with
$b_i\le t_i$ at stage zero. On any local subhost of missing degree at most $t_i$, assume a good
certificate can spend only live edges, avoid the deep region and incur child degree at most
$c_i$. Starting from the original host, good certificates then execute $L$ stages, subtracting
exactly each stage's union of expenditures. At stage $L$ the missing degrees meet their
tolerances, and every stage-$L+1$ region still agrees with the original host.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortex iteration; simultaneous witness-preserving cut recursion)][glockKuhnLoOsthus2023]. -/
public theorem run_guarded_cuts {V I : Type*} [DecidableEq V] (r L : ℕ) (stage : ℕ → Finset I)
    (full child deep : I → Finset (Finset V)) (orig : Finset (Finset V))
    (base cap tol : I → ℕ) (Cert : I → Type*) [∀ i, Inhabited (Cert i)]
    (used : (i : I) → Cert i → Finset (Finset V))
    (Good : (i : I) → Finset (Finset V) → Cert i → Prop)
    (nest : ∀ i, child i ⊆ full i) (sep : ∀ j, (↑(stage j) : Set I).PairwiseDisjoint full)
    (parent : ∀ j, ∀ i ∈ stage (j + 1), ∃ p ∈ stage j, full i ⊆ child p ∧ base i + cap p ≤ tol i)
    (guard : ∀ j, ∀ i ∈ stage j, ∀ p ∈ stage (j + 2), Disjoint (full i) (full p) ∨ full p ⊆ deep i)
    (holes : ∀ j, ∀ i ∈ stage j, ∀ s : Finset V, s.card = r →
      ((full i \ orig).filter (s ⊆ ·)).card ≤ base i) (start : ∀ i ∈ stage 0, base i ≤ tol i)
    (choose : ∀ j, ∀ i ∈ stage j, ∀ H ⊆ full i, (∀ s : Finset V, s.card = r →
      ((full i \ H).filter (s ⊆ ·)).card ≤ tol i) → ∃ w, Good i H w ∧ used i w ⊆ H ∧
        Disjoint (used i w) (deep i) ∧ ∀ s : Finset V, s.card = r →
          ((child i ∩ used i w).filter (s ⊆ ·)).card ≤ cap i) :
    ∃ (H : ℕ → Finset (Finset V)) (w : ℕ → (i : I) → Cert i), H 0 = orig ∧
      (∀ j < L, H (j+1) = H j \ (stage j).biUnion (fun i ↦ used i (w j i)) ∧
        ∀ i ∈ stage j, Good i (full i ∩ H j) (w j i) ∧ used i (w j i) ⊆ full i ∩ H j) ∧
      (∀ i ∈ stage L, ∀ s : Finset V, s.card = r → ((full i \ H L).filter (s ⊆ ·)).card ≤ tol i) ∧
      ∀ i ∈ stage (L+1), full i ∩ H L = full i ∩ orig := by
  classical
  induction L with
  | zero =>
    exact ⟨fun _ ↦ orig,fun _ _ ↦ default,rfl,by simp,fun i hi s hs ↦
      (holes 0 i hi s hs).trans (start i hi),fun _ _ ↦ rfl⟩
  | succ j ih =>
    obtain ⟨H,w,first,earlier,dense,fresh⟩ := ih
    have pick (i) (hi : i ∈ stage j) := choose j i hi (full i ∩ H j) Finset.inter_subset_left
      (fun s hs ↦ by simpa only [Finset.sdiff_inter_self_left] using dense i hi s hs)
    let z (i : I) : Cert i := if hi : i ∈ stage j then (pick i hi).choose else default
    have spec (i) (hi : i ∈ stage j) := (pick i hi).choose_spec
    have valid (i) (hi : i ∈ stage j) : Good i (full i ∩ H j) (z i) ∧ used i (z i) ⊆ full i ∩ H j ∧
        Disjoint (used i (z i)) (deep i) ∧ ∀ s : Finset V, s.card = r →
          ((child i ∩ used i (z i)).filter (s ⊆ ·)).card ≤ cap i := by
      simpa only [z,dite_eq_left hi] using spec i hi
    let U := (stage j).biUnion fun i ↦ used i (z i)
    let H' := H j \ U
    let G := Function.update H (j+1) H'
    let W := Function.update w j z
    have now : G (j+1) = H' := Function.update_self ..
    have prev (k) (kj : k ≤ j) : G k = H k := Function.update_of_ne (by omega : k ≠ j+1) ..
    have words : W j = z := Function.update_self ..
    refine ⟨G,W,(prev 0 (Nat.zero_le _)).trans first,fun k kj ↦ ?_,fun i hi s hs ↦ ?_,fun i hi ↦ ?_⟩
    · by_cases atJ : k = j
      · subst k; rw [now,prev j le_rfl,words]
        exact ⟨rfl,fun i hi ↦ ⟨(valid i hi).1,(valid i hi).2.1⟩⟩
      · have old : W k = w k := Function.update_of_ne atJ ..
        rw [prev k (by omega),prev (k+1) (by omega),old]; exact earlier k (by omega)
    · rw [now]; obtain ⟨p,hp,sub,price⟩ := parent j i hi
      have loss : full i \ H' ⊆ (full i \ orig) ∪ (child p ∩ used p (z p)) := by
        intro e he; obtain ⟨inF,absent⟩ := Finset.mem_sdiff.mp he
        by_cases raw : e ∈ orig
        · have live := (Finset.mem_inter.mp ((fresh i hi).symm ▸ Finset.mem_inter.mpr ⟨inF,raw⟩)).2
          have hit : e ∈ U := by by_contra no; exact absent (Finset.mem_sdiff.mpr ⟨live,no⟩)
          obtain ⟨k,hk,ek⟩ := Finset.mem_biUnion.mp hit
          have kp : k = p := by
            by_contra ne; exact Finset.disjoint_left.mp (sep j hk hp ne)
              (Finset.mem_inter.mp ((valid k hk).2.1 ek)).1 (nest p (sub inF))
          subst k; exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨sub inF,ek⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨inF,raw⟩)
      have bound := Finset.card_le_card (Finset.filter_subset_filter (s ⊆ ·) loss)
      rw [Finset.filter_union] at bound
      exact ((bound.trans (Finset.card_union_le ..)).trans (Nat.add_le_add (holes _ i hi s hs)
        ((valid p hp).2.2.2 s hs))).trans price
    · rw [now]; obtain ⟨p,hp,sub,_⟩ := parent (j+1) i hi
      ext e; constructor
      · intro he; obtain ⟨inside,live⟩ := Finset.mem_inter.mp he
        have hh := Finset.mem_inter.mpr ⟨nest p (sub inside),(Finset.mem_sdiff.mp live).1⟩
        exact Finset.mem_inter.mpr ⟨inside,(Finset.mem_inter.mp (fresh p hp ▸ hh)).2⟩
      · intro he; obtain ⟨inside,raw⟩ := Finset.mem_inter.mp he
        have hh := Finset.mem_inter.mpr ⟨nest p (sub inside),raw⟩
        have live := (Finset.mem_inter.mp ((fresh p hp).symm ▸ hh)).2
        refine Finset.mem_inter.mpr ⟨inside,Finset.mem_sdiff.mpr ⟨live,fun spent ↦ ?_⟩⟩
        obtain ⟨k,hk,hit⟩ := Finset.mem_biUnion.mp spent
        rcases guard j k hk i hi with dis | deepHit
        · exact Finset.disjoint_left.mp dis (Finset.mem_inter.mp ((valid k hk).2.1 hit)).1 inside
        · exact Finset.disjoint_left.mp (valid k hk).2.2.1 hit (deepHit inside)

end MathlibExt.Combinatorics.UniversalCycles
