/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SignedWordRuns
public import MathlibExt.GroupTheory.SignedWordPairs

/-!
# Shorter solutions of signed word systems

A single compression round has a primitive recursive upper bound on the expansion cost.
-/

@[expose] public section

set_option autoImplicit false

namespace SignedWordSystem

variable {A V : Type}

/-- The code by maximal signed-letter runs. -/
theorem blocks (A : Type) : ∃ P : Packing A (A × ℕ),
    (∀ w, FreeGroup.IsReduced w → (P.code w).IsChain fun x y => x.1 ≠ y.1) ∧
    ∀ (f : ℕ → ℕ) (c : ℕ), (∀ n, f n ≤ c) → ∀ a, (P.decode f a).length ≤ c := by
  classical
  refine ⟨Run.packing A,fun w hw => ?_,fun f c h a => ?_⟩
  · exact (Run.sep w hw).imp (fun _ _ h e => h (congrArg Prod.fst e))
  · change (Run.decode f a).length ≤ _
    simpa only [Run.decode,List.length_replicate] using h a.2

/-- A disjoint pair code with small total price on a given system. -/
theorem pair_packing (S : System A V) (n : ℕ) (hw : width S ≤ n) (hs : size S ≤ 102 * n)
    (σ : V → Word A) (hσ : Separated σ S) : ∃ (D : Type) (P : Packing A D),
      P.total S ≤ 100 * n ∧
      (∀ w, (w.IsChain fun x y => x.1 ≠ y.1) → FreeGroup.IsReduced (P.code w)) ∧
      ∀ a, (P.decode id a).length ≤ 2 := by
  obtain ⟨k,ρ,χ,h⟩ := PairCode.choose_colouring S n hw hs σ hσ
  refine ⟨PairCode.Alphabet A, PairCode.packing ρ χ, h, PairCode.reduced ρ χ, ?_⟩
  rintro (a | ⟨x,y⟩)
  · exact Nat.le_succ 1
  · exact le_rfl

/-- Maximal runs are compressed to single letters. -/
theorem block_round (S : System A V) (n m : ℕ) (hw : width S ≤ n) (hs : size S ≤ 100 * n)
    (hg : ∃ σ, Good σ S ∧ ∀ i, (σ i).length ≤ m + 1) :
    ∃ T : System (A × ℕ) V, width T ≤ n ∧ size T ≤ 102 * n ∧
      (∃ τ, Separated τ T ∧ ∀ i, (τ i).length ≤ m) ∧
      ∀ b, Small T b → Small S (exponentBound (500 * n) * (b + 2)) := by
  obtain ⟨σ,hσ,hm⟩ := hg
  obtain ⟨P,ho,hc⟩ := blocks A
  obtain ⟨T,τ,L,ht,hp,hl,ha,he,hd⟩ := P.run σ S
  have hprice := P.total_le S
  refine ⟨T,ht.trans hw,by omega,⟨τ,fun e h => ?_,fun i => ?_⟩,?_⟩
  · obtain ⟨a,ha,hx,hy⟩ := he e h
    rw [hx,hy,← (hσ a ha).1]
    exact ⟨rfl,ho _ (hσ a ha).2⟩
  · exact (ha i).trans (by have := hm i; omega)
  · obtain ⟨f,_,h1,hb,hadd⟩ := shorten L
    refine hd f ⟨h1,hadd⟩ _ (hc f _ fun x => (hb x).trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.mul_le_mul (by omega) (by omega)

/-- Pair compression on alternating blocks, respecting the involution. -/
theorem pair_round (S : System A V) (n m : ℕ) (hw : width S ≤ n) (hs : size S ≤ 102 * n)
    (hg : ∃ σ, Separated σ S ∧ ∀ i, (σ i).length ≤ m) :
    ∃ (D : Type) (T : System D V), width T ≤ n ∧ size T ≤ 100 * n ∧
      (∃ τ, Good τ T ∧ ∀ i, (τ i).length ≤ m) ∧
      ∀ b, Small T b → Small S (2 * (b + 2)) := by
  obtain ⟨σ,hσ,hm⟩ := hg
  obtain ⟨D,P,ht,ho,hc⟩ := pair_packing S n hw hs σ hσ
  obtain ⟨T,τ,L,hv,hp,_,ha,he,hd⟩ := P.run σ S
  refine ⟨D,T,hv.trans hw,hp.trans ht,⟨τ,fun e h => ?_,fun i => ?_⟩,
    hd id ⟨rfl,fun _ _ _ _ _ => rfl⟩ _ hc⟩
  · obtain ⟨a,ha,hx,hy⟩ := he e h
    rw [hx,hy,← (hσ a ha).1]
    exact ⟨rfl,ho _ (hσ a ha).2⟩
  · exact (ha i).trans ((Nat.sub_le _ _).trans (hm i))

/-- Compressing runs and then pairs of letters has a uniform bound on solution expansion. -/
theorem compression_step : ∃ C : ℕ → ℕ, Primrec C ∧
    ∀ {A V : Type} (S : System A V) (n m : ℕ), width S ≤ n → size S ≤ 100 * n →
      (∃ σ, Good σ S ∧ ∀ i, (σ i).length ≤ m + 1) →
      ∃ (D : Type) (T : System D V), width T ≤ n ∧ size T ≤ 100 * n ∧
        (∃ τ, Good τ T ∧ ∀ i, (τ i).length ≤ m) ∧
        ∀ b, Small T b → Small S (C n * (b + 1)) := by
  refine ⟨fun n => exponentBound (500 * n) * 6, Primrec.nat_mul.comp
    (primrec_exponentBound.comp (Primrec.nat_mul.comp (Primrec.const 500) Primrec.id))
    (Primrec.const 6), ?_⟩
  intro A V S n m hw hs hg
  obtain ⟨U,hu,hl,ha,unblock⟩ := block_round S n m hw hs hg
  obtain ⟨D,T,ht,hz,hg',unpair⟩ := pair_round U n m hu hl ha
  refine ⟨D,T,ht,hz,hg',fun b hb => (unblock _ (unpair _ hb)).mono ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

end SignedWordSystem
