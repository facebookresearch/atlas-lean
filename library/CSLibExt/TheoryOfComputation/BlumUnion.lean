/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Blum
import CSLibExt.Computability.Decidability.BlumGap
import MathlibExt.Computability.RE

/-!
# The McCreight–Meyer union theorem

Assign a row `i` to each pair of a program and a proposed threshold. At the first input
at or beyond that threshold where the program misses its row's bound, choose a row no
higher than `i`. Each pair constrains the choice at most once, so the chosen rows tend
to infinity. Conversely, a program meeting the chosen bound from its proposed threshold
onwards cannot have such a first miss.
-/

@[expose] public section

namespace Cslib.BlumUnionWanted

open Cslib.Decidability Filter
open Nat.Partrec (Code)

-- At stage n, take the least index reporting its first occurrence of P, capped at n.
private theorem exists_selector {P : ℕ → ℕ → Prop}
    (hP : ComputablePred fun z : ℕ × ℕ => P z.1 z.2) :
    ∃ r : ℕ → ℕ, Computable r ∧ (∀ i, ∀ᶠ n in atTop, i ≤ r n) ∧
      ∀ i, (∃ n, P n i) → ∃ n, P n i ∧ r n ≤ i := by
  classical
  let Q (n i : ℕ) := n ≤ i ∨ P n i ∧ ∀ k < n, ¬ P k i
  have hex (n : ℕ) : ∃ i, Q n i := ⟨n, Or.inl le_rfl⟩
  have hQ : ComputablePred fun z : ℕ × ℕ => Q z.1 z.2 := by
    refine MetaMathlibExt.ComputablePred.or Primrec.nat_le.computablePred
      (MetaMathlibExt.ComputablePred.and hP ?_)
    apply BlumGapWanted.computableBall Computable.fst
    have harg : Computable fun z : (ℕ × ℕ) × ℕ => (z.2, z.1.2) :=
      Computable.snd.pair (Computable.snd.comp Computable.fst)
    exact (hP.not.decide.comp harg).computablePred
  let r (n : ℕ) := Nat.find (hex n)
  refine ⟨r, Computable.find hQ hex, ?_, ?_⟩
  · intro i
    induction i with
    | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
    | succ i ih =>
      have hlate : ∀ᶠ n in atTop, ¬ Q n i := by
        by_cases h : ∃ k, P k i
        · obtain ⟨k, hk⟩ := h
          filter_upwards [eventually_gt_atTop i, eventually_gt_atTop k] with n hi hn
          exact fun hq => (hq.resolve_left hi.not_ge).2 k hn hk
        · filter_upwards [eventually_gt_atTop i] with n hi
          exact fun hq => h ⟨n, (hq.resolve_left hi.not_ge).1⟩
      filter_upwards [ih, hlate] with n hn hq
      exact Nat.succ_le_of_lt (lt_of_le_of_ne hn fun he => hq (he.symm ▸ Nat.find_spec (hex n)))
  · intro i h
    exact ⟨Nat.find h, Nat.find_spec h,
      Nat.find_min' (hex _) (Or.inr ⟨Nat.find_spec h, fun _ hk => Nat.find_min h hk⟩)⟩

-- The index simultaneously names the row, the program and the proposed threshold.
private def Miss (Φ : BlumMeasure) (t : ℕ → ℕ → ℕ) (n i : ℕ) : Prop :=
  i.unpair.2 ≤ n ∧ ¬ ∃ m, m ≤ t i n ∧ Φ.cost (Denumerable.ofNat Code i.unpair.1) n = Part.some m

private theorem computableMiss (Φ : BlumMeasure) {t : ℕ → ℕ → ℕ} (ht : Computable₂ t) :
    ComputablePred fun z : ℕ × ℕ => Miss Φ t z.1 z.2 := by
  classical
  refine MetaMathlibExt.ComputablePred.and
    (Primrec.nat_le.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      Primrec.fst).computablePred ?_
  have h : ComputablePred fun z : ℕ × ℕ => ∀ m < t z.2 z.1 + 1,
      Φ.cost (Denumerable.ofNat Code z.2.unpair.1) z.1 ≠ Part.some m := by
    apply BlumGapWanted.computableBall
      (Computable.succ.comp (ht.comp Computable.snd Computable.fst))
    let pack (z : (ℕ × ℕ) × ℕ) := Nat.pair z.1.2.unpair.1 (Nat.pair z.1.1 z.2)
    have hp : Computable pack := Primrec₂.natPair.to_comp.comp
      (Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.fst)))
      (Primrec₂.natPair.to_comp.comp (Computable.fst.comp Computable.fst) Computable.snd)
    refine ComputablePred.not ?_
    refine ComputablePred.computable_iff.mpr ⟨_, Φ.graph_decidable.decide.comp hp, ?_⟩
    funext z
    simp [pack]
  exact h.of_eq fun z => by simp [Nat.lt_succ_iff]

/-- **The McCreight–Meyer union theorem.** For every Blum measure `Φ` and every uniformly
computable sequence of total bounds `t` nondecreasing in the row index at each input, there
is a total computable bound `g` whose Blum class is the union of the classes of the rows.
Membership means that some program computing the given partial function has defined cost
within the bound for all but finitely many inputs.

Source: [E. M. McCreight and A. R. Meyer, *Classes of computable functions defined by bounds
on computation* (STOC 1969, pp. 79–88)][mccreight1969classes] (not read; unverified).
For the axioms and eventual classes: [M. Blum, *A machine-independent theory of the complexity
of recursive functions* (Definitions 1 and 2)][blum1967machine] (not read; unverified). -/
theorem blum_union :
  ∀ (Φ : Cslib.Decidability.BlumMeasure) (t : ℕ → ℕ → ℕ),
    Computable₂ t → (∀ i n, t i n ≤ t (i + 1) n) →
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ f : ℕ →. ℕ,
      (∃ i, Cslib.Decidability.BlumClass Φ (t i) f) ↔
        Cslib.Decidability.BlumClass Φ g f := by
  intro Φ t ht hstep
  obtain ⟨r, hr, hlarge, hmiss⟩ := exists_selector (computableMiss Φ ht)
  have hmono (n : ℕ) : Monotone fun i => t i n := monotone_nat_of_le_succ fun i => hstep i n
  refine ⟨fun n => t (r n) n, ht.comp hr Computable.id, fun f => ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    exact BlumClass.mono ((hlarge i).mono fun n hn => hmono n hn) hi
  · intro hf
    obtain ⟨c, hc, N, hN⟩ := (blumClass_iff _ _ _).mp hf
    let i := Nat.pair (Encodable.encode c) N
    have hcode : Denumerable.ofNat Code i.unpair.1 = c := by simp [i]
    have hstart : i.unpair.2 = N := by simp [i]
    refine ⟨i, (blumClass_iff _ _ _).mpr ⟨c, hc, N, ?_⟩⟩
    intro n hn
    by_contra h
    have hbad : Miss Φ t n i := by simpa [Miss, hcode, hstart, hn] using h
    obtain ⟨k, ⟨hk, hfail⟩, hrow⟩ := hmiss i ⟨n, hbad⟩
    obtain ⟨m, hm, hcost⟩ := hN k (hstart ▸ hk)
    exact hfail ⟨m, hm.trans (hmono k hrow), by rw [hcode]; exact hcost⟩

end Cslib.BlumUnionWanted
