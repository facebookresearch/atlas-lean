/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.NA.MichelUnaryWitness
import Mathlib.Order.Preorder.Finite

/-!
# Michel's lower bound over three letters

Cut a complement run only between complete encoded permutations. A shared
recurrent state would join two different permutation orders in one repeating
period. The resulting recurring pairs cannot be acyclic, since otherwise the
permutation relating the two orders would be strictly increasing.
-/

@[expose] public section

namespace Cslib.Automata.NA.Buchi.Michel

open Filter ωSequence ωAcceptor _root_.Relation

variable {n : ℕ}

-- Each period contains a path through the numbered letters, starting at offset p.length.
private theorem path_in_period (σ : Equiv.Perm (Fin (n + 1)))
    (u p t : List (Option (Fin (n + 1)))) {i j : Fin (n + 1)} (hij : i < j) :
    TransGen (RecurringPair (u ++ω (const (p ++ (permutationBlock σ ++ t))).flatten))
      (σ i) (σ j) := by
  let v := p ++ (permutationBlock σ ++ t)
  let w := u ++ω (const v).flatten
  have hp : ∀ k, 0 < ((const v) k).length := by simp [v, permutationBlock]
  have readAt (k : ℕ) (a : Fin (n + 1)) :
      w (u.length + ((const v).cumLen k + (p.length + a.val))) = some (σ a) := by
    have ha := a.isLt
    have hs : p.length + a.val < ((const v) k).length := by
      simp [v, permutationBlock]
      omega
    unfold w
    rw [get_append_right, flatten_get_add _ hs hp]
    rw [get_const] at hs
    change v[p.length + a.val]'hs = _
    dsimp only [v, permutationBlock] at hs ⊢
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    rw [List.getElem_append_left (by simp), List.getElem_append_left (by simpa using ha),
      List.getElem_ofFn]
  have step (a : Fin n) : RecurringPair w (σ a.castSucc) (σ a.succ) := by
    apply frequently_atTop.mpr
    intro k
    refine ⟨u.length + ((const v).cumLen k + (p.length + a.val)), ?_,
      readAt k a.castSucc, ?_⟩
    · have h := (cumLen_strictMono hp).le_apply (x := k)
      omega
    · simpa only [Fin.val_succ, Nat.add_assoc] using readAt k a.succ
  induction j using Fin.induction with
  | zero => exact False.elim ((Nat.not_lt_zero i.val) hij)
  | succ j ih =>
    rcases lt_or_eq_of_le (Fin.le_castSucc_iff.mpr hij) with h | h
    · exact (ih h).tail (step j)
    · subst i
      exact .single (step j)

private theorem mixed_period (σ τ : Equiv.Perm (Fin (n + 1))) (hne : σ ≠ τ)
    (u a b : List (Option (Fin (n + 1)))) :
    u ++ω (const ((permutationBlock σ ++ a) ++ (permutationBlock τ ++ b))).flatten ∈
      language (automaton (n + 1)) := by
  rw [mem_language_iff_recurringCycle]
  by_contra h
  have mono : StrictMono (fun i => σ.symm (τ i)) := by
    intro i j hij
    by_contra! hji
    have hpath := path_in_period τ u (permutationBlock σ ++ a) b hij
    have hback := path_in_period σ u [] (a ++ (permutationBlock τ ++ b))
      (lt_of_le_of_ne hji (fun he => hij.ne (τ.injective (σ.symm.injective he.symm))))
    rw [List.nil_append, ← List.append_assoc, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at hback
    exact h ⟨_, hpath.trans hback⟩
  apply hne
  ext i
  exact congrArg Fin.val (σ.symm.injective ((σ.symm_apply_apply i).trans mono.apply_eq.symm))

private abbrev blocks (σ : Equiv.Perm (Fin n)) :=
  const ((permutationBlock σ).flatMap code)

private theorem blocks_pos (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    0 < (blocks σ k).length := by
  simp [blocks, permutationBlock, code]

-- Even when a loop has many periods, it begins with a full permutation block.
private theorem decode_interval (σ : Equiv.Perm (Fin n)) {i j : ℕ} (hij : i ≤ j) :
    ∃ a, (blocks σ).flatten.extract ((blocks σ).cumLen i) ((blocks σ).cumLen j) =
      a.flatMap code ∧ (i < j → ∃ t, a = permutationBlock σ ++ t) := by
  have hm := cumLen_strictMono (blocks_pos σ)
  induction j, hij using Nat.le_induction with
  | base => exact ⟨[], extract_eq_nil, fun h => (lt_irrefl _ h).elim⟩
  | succ j hij ih =>
    rcases hij.eq_or_lt with he | h
    · subst j
      exact ⟨permutationBlock σ, extract_flatten (blocks_pos σ) i, fun _ => ⟨[], by simp⟩⟩
    obtain ⟨a, ha, ht⟩ := ih
    obtain ⟨t, rfl⟩ := ht h
    refine ⟨(permutationBlock σ ++ t) ++ permutationBlock σ, ?_,
      fun _ => ⟨t ++ permutationBlock σ, List.append_assoc _ _ _⟩⟩
    rw [← append_extract_extract (hm h).le (hm (Nat.lt_succ_self j)).le, ha,
      extract_flatten (blocks_pos σ)]
    simp only [List.flatMap_append, blocks, get_const]

-- The common state need not be accepting. Split one return at an actual accepting
-- visit, which can lie strictly inside an individual letter code.
private theorem disjoint_returns {Q : Type*} {B : Buchi Q (Option Bool)}
    (hB : language B = (language (ternary (n + 1)))ᶜ)
    {σ τ : Equiv.Perm (Fin (n + 1))} (hne : σ ≠ τ)
    {r s : ωSequence Q} (hr : B.Run (blocks σ).flatten r) (hs : B.Run (blocks τ).flatten s)
    (ha : ∃ᶠ j in atTop, r j ∈ B.accept) {q : Q}
    (hrq : ∃ᶠ i in atTop, r ((blocks σ).cumLen i) = q)
    (hsq : ∃ᶠ l in atTop, s ((blocks τ).cumLen l) = q) : False := by
  let f := (blocks σ).cumLen
  let g := (blocks τ).cumLen
  have hf : StrictMono f := cumLen_strictMono (blocks_pos σ)
  have hg : StrictMono g := cumLen_strictMono (blocks_pos τ)
  obtain ⟨i, _, hi⟩ := frequently_atTop.mp hrq 0
  obtain ⟨j, hj, hz⟩ := frequently_atTop.mp ha (f i)
  obtain ⟨k, hk, hkq⟩ := frequently_atTop.mp hrq (j + 1)
  obtain ⟨l, _, hl⟩ := frequently_atTop.mp hsq 0
  obtain ⟨m, hm, hmq⟩ := frequently_atTop.mp hsq (l + 1)
  have hjk : j < f k := lt_of_lt_of_le (show j < k from hk) hf.le_apply
  have hik : i < k := hf.lt_iff_lt.mp (hj.trans_lt hjk)
  have hlm : l < m := hm
  let u := (blocks σ).flatten.extract 0 (f i)
  let a := (blocks σ).flatten.extract (f i) j
  let b := (blocks σ).flatten.extract j (f k)
  let c := (blocks τ).flatten.extract (g l) (g m)
  have hu : B.MTr (r 0) u q := hi ▸ hr.trans.extract_mTr (Nat.zero_le (f i))
  have ha' : B.MTr q a (r j) := hi ▸ hr.trans.extract_mTr hj
  have hb : B.MTr (r j) b q := hkq ▸ hr.trans.extract_mTr hjk.le
  have hc : B.MTr q c q := by
    simpa only [g, hl, hmq] using hs.trans.extract_mTr (hg hlm).le
  have hne' : a ++ (b ++ c) ≠ [] := by
    intro h
    have he := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).2
    exact (hg hlm).not_ge (extract_eq_nil_iff.mp he)
  have hac := lasso_of_loop_visit hr.start hz hu ha' (hb.comp _ hc) hne'
  rw [hB] at hac
  apply hac
  obtain ⟨v, hv, _⟩ := decode_interval σ (Nat.zero_le i)
  obtain ⟨x, hx, hx'⟩ := decode_interval σ hik.le
  obtain ⟨y, hy, hy'⟩ := decode_interval τ hlm.le
  obtain ⟨p, rfl⟩ := hx' hik
  obtain ⟨t, rfl⟩ := hy' hlm
  have hab : a ++ b = (permutationBlock σ ++ p).flatMap code :=
    (append_extract_extract hj hjk.le).trans hx
  have accepted := (encodeWord_mem_iff _).mpr (mixed_period σ τ hne v p t)
  rw [encodeWord_append, encodeWord_repeat (by simp [permutationBlock]),
    List.flatMap_append] at accepted
  rw [← List.append_assoc, hab]
  exact (show u = v.flatMap code from hv).symm ▸
    (show c = (permutationBlock τ ++ t).flatMap code from hy).symm ▸ accepted

private theorem factorial_ternary {Q : Type*} [Fintype Q] (B : Buchi Q (Option Bool))
    (hB : language B = (language (ternary (n + 1)))ᶜ) :
    (n + 1).factorial ≤ Fintype.card Q := by
  classical
  have runs (σ : Equiv.Perm (Fin (n + 1))) :
      ∃ r, B.Run (blocks σ).flatten r ∧ ∃ᶠ j in atTop, r j ∈ B.accept := by
    apply mem_language_iff.mp
    rw [hB]
    have h : encodeWord (permutationWord σ) ∉ language (ternary (n + 1)) :=
      fun he => permutationWord_not_mem σ ((encodeWord_mem_iff _).mp he)
    rw [permutationWord, encodeWord_repeat (by simp [permutationBlock])] at h
    exact h
  choose r hr ha using runs
  have returns (σ : Equiv.Perm (Fin (n + 1))) :
      ∃ q, ∃ᶠ i in atTop, r σ ((blocks σ).cumLen i) = q := by
    let visits : ωSequence Q := fun i => r σ ((blocks σ).cumLen i)
    obtain ⟨q, _, hq⟩ := frequently_in_finite_type.mp
      (show ∃ᶠ i in atTop, visits i ∈ Set.univ from .of_forall fun _ => Set.mem_univ _)
    exact ⟨q, hq⟩
  choose q hq using returns
  have inj : Function.Injective q := by
    intro σ τ he
    by_contra hne
    exact disjoint_returns hB hne (hr σ) (hr τ) (ha σ) (hq σ) (he ▸ hq τ)
  simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_le_of_injective q inj

/-- **Michel's lower bound over a fixed alphabet.** For every `n ≥ 1`, the original
`n + 2` state witness accepts exactly the words with a cycle of recurring adjacent
numbered pairs and rejects every delimited permutation word. Coding the delimiter
by itself and each numbered letter `i` by `i.val + 1` zeros and one final one gives
a `4 * n + 2` state ternary witness that agrees on every encoded word. Each complement,
taken over all infinite words of its respective alphabet, needs at least `n!` states
in any finite nondeterministic Büchi automaton.

The original clauses use `card_state`, `factorial_le_card_of_complement`,
`mem_language_iff_recurringCycle` and `permutationWord_not_mem`. For the ternary
bound, choose a recurrent state on each accepting run at whole permutation boundaries.

Source: W. Thomas, *Languages, automata, and logic*, Bericht 9607, Universität Kiel
(1996), Theorem 5.8 and its proof (not read; unverified). -/
theorem fixedAlphabet_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (State n) = n + 2 ∧
    (∀ (R : Type) [Fintype R] (D : Buchi R (Option (Fin n))),
      language D = (language (automaton n))ᶜ → n.factorial ≤ Fintype.card R) ∧
    (∀ w, w ∈ language (automaton n) ↔ ∃ a, TransGen (RecurringPair w) a a) ∧
    (∀ σ : Equiv.Perm (Fin n), permutationWord σ ∉ language (automaton n)) ∧
    Fintype.card (CodeState n) = 4 * n + 2 ∧
    (∀ w, encodeWord w ∈ language (ternary n) ↔ w ∈ language (automaton n)) ∧
    (∀ (R : Type) [Fintype R] (B : Buchi R (Option Bool)),
      language B = (language (ternary n))ᶜ → n.factorial ≤ Fintype.card R) := by
  refine ⟨card_state n, fun _ _ D => factorial_le_card_of_complement D,
    fun _ => mem_language_iff_recurringCycle, permutationWord_not_mem,
    card_codeState n, encodeWord_mem_iff, ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact fun _ _ B => factorial_ternary B

end Cslib.Automata.NA.Buchi.Michel
