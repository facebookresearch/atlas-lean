/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# A phase of recompression
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Recompression.Pop

/-!
# A phase of recompression

`phase S R G` moves letters out of the rules of `G` below `R` as the scheme `S` says, and then
compresses the bodies by the joiner of `S`. For a sound scheme, the phase compresses the strings of
all rules from `R` on (`eval_phase`).
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

/-! ### Sealed lists -/

/-- **Sealed lists of symbols.** The list is separated, and a nonterminal at one of its ends has a
letter there that is never joined with a letter outside. -/
structure Sealed (j : Joiner) (G : Grammar) (l : List Sym) : Prop where
  sep : Separated j G l
  head : ∀ s ∈ l.head?, s.2 = 0 → ∀ c, j.test (c, 1) (firstL G s, 1) = false
  last : ∀ s ∈ l.getLast?, s.2 = 0 → ∀ c, j.test (lastL G s, 1) (c, 1) = false

variable {j : Joiner} {G : Grammar}

private theorem sealed_nil : Sealed j G [] := ⟨⟨by simp, List.isChain_nil⟩, by simp, by simp⟩

private theorem Sealed.append {l m : List Sym} (hl : Sealed j G l) (hm : Sealed j G m) :
    Sealed j G (l ++ m) := by
  refine ⟨⟨fun s hs => (List.mem_append.mp hs).elim (hl.sep.1 s) (hm.sep.1 s),
    List.IsChain.append hl.sep.2 hm.sep.2 fun s hs t ht hst => ⟨fun h0 => ?_, fun h0 => ?_⟩⟩,
    ?_, ?_⟩
  · exact Bool.false_ne_true ((hl.last s hs h0 _).symm.trans hst)
  · exact Bool.false_ne_true ((hm.head t ht h0 _).symm.trans hst)
  · rcases l with _ | ⟨s, l⟩
    · exact hm.head
    · exact hl.head
  · rcases List.eq_nil_or_concat' m with rfl | ⟨m, s, rfl⟩
    · simpa using hl.last
    · simpa [← List.append_assoc] using hm.last

private theorem sealed_flatMap {f : Sym → List Sym} : ∀ {b : List Sym},
    (∀ s ∈ b, Sealed j G (f s)) → Sealed j G (b.flatMap f)
  | [], _ => sealed_nil
  | s :: b, h => (h s (by simp)).append (sealed_flatMap fun t ht => h t (by simp [ht]))

private theorem symStr_letter_ne_nil (G : Grammar) {s : Sym} (hs : s.2 ≠ 0) : symStr G s ≠ [] := by
  rw [symStr_letter G hs]
  simpa using hs

private theorem sealed_letters : ∀ {l : List Sym}, (∀ s ∈ l, s.2 ≠ 0) → Sealed j G l
  | [], _ => sealed_nil
  | s :: l, h => Sealed.append (l := [s])
      ⟨⟨by simpa using symStr_letter_ne_nil G (h s (by simp)), List.isChain_singleton s⟩,
        by simpa using fun h0 => absurd h0 (h s (by simp)),
        by simpa using fun h0 => absurd h0 (h s (by simp))⟩
      (sealed_letters fun t ht => h t (by simp [ht]))

/-- A nonterminal between at most one letter symbol before it and at most one after it. -/
private theorem sealed_ends {P Q : List Sym} {s : Sym} (hs : symStr G s ≠ []) (h0 : s.2 = 0)
    (hP : (∃ t, P = [t] ∧ t.2 ≠ 0 ∧ j.test (t.1, 1) (firstL G s, 1) = false) ∨
      P = [] ∧ ∀ c, j.test (c, 1) (firstL G s, 1) = false)
    (hQ : (∃ t, Q = [t] ∧ t.2 ≠ 0 ∧ j.test (lastL G s, 1) (t.1, 1) = false) ∨
      Q = [] ∧ ∀ c, j.test (lastL G s, 1) (c, 1) = false) :
    Sealed j G (P ++ [s] ++ Q) := by
  rcases hP with ⟨t, rfl, ht, h₁⟩ | ⟨rfl, h₁⟩ <;> rcases hQ with ⟨u, rfl, hu, h₂⟩ | ⟨rfl, h₂⟩ <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp_all [crosses, firstL_letter, lastL_letter, symStr_letter_ne_nil]

private theorem firstL_append (H : Grammar) {s : Sym} (hs : s.2 = 0 → s.1 < G.length) :
    firstL (G ++ H) s = firstL G s := by rw [firstL, symStr_append H hs, firstL]

private theorem lastL_append (H : Grammar) {s : Sym} (hs : s.2 = 0 → s.1 < G.length) :
    lastL (G ++ H) s = lastL G s := by rw [lastL, symStr_append H hs, lastL]

private theorem Separated.append (H : Grammar) {l : List Sym} (h : Separated j G l)
    (hl : ∀ s ∈ l, s.2 = 0 → s.1 < G.length) : Separated j (G ++ H) l :=
  ⟨fun s hs => by rw [symStr_append H (hl s hs)]; exact h.1 s hs,
    List.IsChain.imp_of_mem_imp (fun s t hs ht hst => by
      rwa [crosses, lastL_append H (hl s hs), firstL_append H (hl t ht)]) h.2⟩

private theorem Sealed.append_grammar (H : Grammar) {l : List Sym} (h : Sealed j G l)
    (hl : ∀ s ∈ l, s.2 = 0 → s.1 < G.length) : Sealed j (G ++ H) l :=
  ⟨h.sep.append H hl,
    fun s hs => by rw [firstL_append H (hl s (List.mem_of_mem_head? hs))]; exact h.head s hs,
    fun s hs => by rw [lastL_append H (hl s (List.mem_of_mem_getLast? hs))]; exact h.last s hs⟩

/-! ### Sound schemes -/

/-- **Sound schemes.** Joining before letters are taken keeps strings; a letter that is not taken
from the start or from the end of a body is never joined with a letter outside; and in a sealed list
whose symbols have been joined by `S.pre`, two adjacent symbols whose letters are still to be joined
are letter symbols that are not taken from an end. -/
structure Scheme.Sound (S : Scheme) : Prop where
  pre : S.pre.Exact
  join : S.join.Proper
  first : ∀ a, S.first a = false → ∀ c, S.join.test (c, 1) (a, 1) = false
  last : ∀ a, S.last a = false → ∀ c, S.join.test (a, 1) (c, 1) = false
  prepare : ∀ G b, Sealed S.join G b → (joinAll S.pre b).IsChain fun s t =>
    crosses S.join G s t = true → (s.2 ≠ 0 ∧ t.2 ≠ 0) ∧ S.first s.1 = false ∧ S.last t.1 = false

/-- **References below `R`.** Every nonterminal of rule `k` names a rule below `R` or a rule from
`k` on. -/
def RefsBelow (R : ℕ) (G : Grammar) : Prop :=
  ∀ k < G.length, ∀ s ∈ G.getD k [], s.2 = 0 → s.1 < R ∨ k ≤ s.1

/-- The invariant of `popData`, for the data `acc` of the processed rules. -/
private structure Uncrossed (S : Scheme) (R : ℕ) (acc : List PopData) : Prop where
  refs : ∀ k < acc.length, ∀ s ∈ (acc.getD k ([], [], [])).1, s.2 = 0 → s.1 < k ∧ s.1 < R
  sep : ∀ x ∈ acc, Separated S.join (acc.map (·.1)) x.1
  closed : ∀ k < acc.length, k < R → Sealed S.join (acc.map (·.1)) (expandSym acc (k, 0))

private theorem flatMap_ends {b : List Sym} (hb : ∀ s ∈ b, symStr G s ≠ []) (hne : b ≠ []) :
    ∃ s ∈ b.head?, ∃ t ∈ b.getLast?, (b.flatMap (symStr G)).headD 0 = firstL G s ∧
      (b.flatMap (symStr G)).getLastD 0 = lastL G t := by
  obtain ⟨s, b', hs⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨b'', t, ht⟩ := (List.eq_nil_or_concat' b).resolve_left hne
  refine ⟨s, by simp [hs], t, by simp [ht], ?_, ?_⟩
  · obtain ⟨a, w, hw⟩ := List.exists_cons_of_ne_nil (hb s (by simp [hs]))
    simp [hs, firstL, hw]
  · obtain ⟨w, a, hw⟩ := (List.eq_nil_or_concat' (symStr G t)).resolve_left (hb t (by simp [ht]))
    simp [ht, lastL, hw, List.getLastD_eq_getLast?, ← List.append_assoc]

private theorem uncrossed_popData {S : Scheme} (hS : S.Sound) {R : ℕ} : ∀ {G : Grammar},
    RefsBelow R G → Uncrossed S R (popData S R G) := by
  intro G
  induction G using List.reverseRecOn with
  | nil => exact fun _ => ⟨fun k hk => absurd hk (Nat.not_lt_zero k), by simp [popData, ruleRec],
      fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | append_singleton G b ih =>
    intro hG
    obtain ⟨i₁, i₂, i₃⟩ := ih fun k hk s hs h0 =>
      hG k (by simp; omega) s (by rwa [List.getD_append _ _ _ _ hk]) h0
    have hb : ∀ s ∈ b, s.2 = 0 → s.1 < R ∨ G.length ≤ s.1 := fun s hs h0 =>
      hG G.length (by simp) s (by simp [hs]) h0
    have hsmall := smallEnds_popData S R G
    have hlen := length_popData S R G
    rw [popData_snoc]
    set acc := popData S R G
    set H := acc.map (·.1) with hH
    have hHlen : H.length = acc.length := List.length_map _
    -- The expanded body, and the body after joining.
    set e := b.flatMap (expandSym acc) with he_def
    have hent : ∀ s ∈ e, s.2 = 0 → s.1 < acc.length ∧ s.1 < R := fun s hs h0 => by
      obtain ⟨t, ht, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨rfl, hlt⟩ := expandSym_lt hsmall hs h0
      exact ⟨hlt, (hb s ht h0).resolve_right (by omega)⟩
    have he : Sealed S.join H e := sealed_flatMap fun s hs => by
      by_cases h0 : s.2 = 0
      · obtain ⟨x, ℓ⟩ := s
        obtain rfl : ℓ = 0 := h0
        by_cases hx : x < acc.length
        · exact i₃ x hx ((hb _ hs rfl).resolve_right (by simp only; omega))
        · simpa [expandSym, hx] using sealed_nil
      · simpa [expandSym, h0] using sealed_letters (by simpa using h0)
    set m := joinAll S.pre e with hm_def
    have hm₀ : ∀ s ∈ m, s.2 = 0 → s ∈ e := fun s hs => mem_of_mem_joinAll hS.pre.toProper hs
    have hm₁ : ∀ s ∈ m, symStr H s ≠ [] := fun s hs => by
      by_cases h0 : s.2 = 0
      · exact he.sep.1 s (hm₀ s hs h0)
      · exact symStr_letter_ne_nil H h0
    have hm₂ := hS.prepare H e he
    -- The new data.
    set x := popRule S R acc b with hx_def
    have hx : allSyms x = m := allSyms_popRule S R acc b
    have hxm : ∀ s ∈ x.1, s ∈ m := fun s hs =>
      hx ▸ List.mem_append_left _ (List.mem_append_right _ hs)
    have hxr : ∀ s ∈ x.1, s.2 = 0 → s.1 < acc.length ∧ s.1 < R := fun s hs h0 =>
      hent s (hm₀ s (hxm s hs) h0) h0
    have hxH : ∀ s ∈ x.1, s.2 = 0 → s.1 < H.length := fun s hs h0 => hHlen ▸ (hxr s hs h0).1
    have hmap : (acc ++ [x]).map (·.1) = H ++ [x.1] := by simp [hH]
    have hacc : ∀ y ∈ acc, ∀ s ∈ y.1, s.2 = 0 → s.1 < H.length := fun y hy s hs h0 => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
      have := (i₁ k hk s (by rwa [List.getD_eq_getElem _ _ hk]) h0).1
      omega
    refine ⟨fun k hk s hs h0 => ?_, fun y hy => ?_, fun k hk hkR => ?_⟩
    · -- The nonterminals of the new bodies.
      by_cases hka : k < acc.length
      · exact i₁ k hka s (by rwa [List.getD_append _ _ _ _ hka] at hs) h0
      · obtain rfl : k = acc.length := by simp at hk; omega
        exact hxr s (by simpa using hs) h0
    · -- The new bodies are separated.
      rw [hmap]
      rcases List.mem_append.mp hy with hy | hy
      · exact (i₂ y hy).append _ (hacc y hy)
      · rw [List.mem_singleton.mp hy]
        refine Separated.append _ ⟨fun s hs => hm₁ s (hxm s hs), ?_⟩ hxH
        exact (List.IsChain.infix (hm₂.imp fun _ _ h h' => (h h').1) ⟨x.2.1, x.2.2, hx⟩)
    · -- The expansions of the nonterminals are sealed.
      rw [hmap]
      by_cases hka : k < acc.length
      · rw [expandSym_append x hka]
        refine (i₃ k hka hkR).append_grammar _ fun s hs h0 => ?_
        have := expandSym_lt hsmall hs h0
        rw [hHlen, this.1]
        exact hka
      · obtain rfl : k = acc.length := by simp at hk; omega
        have hsmallx : ∀ s ∈ x.2.1 ++ x.2.2, s.2 ≠ 0 := by
          have := smallEnds_popData S R (G ++ [b])
          rw [popData_snoc] at this
          exact (this x (by simp [hx_def, acc])).2.2
        have hexp : expandSym (acc ++ [x]) (acc.length, 0) =
            x.2.1 ++ (if x.1 = [] then [] else [(acc.length, 0)]) ++ x.2.2 := by simp [expandSym]
        rw [hexp]
        split_ifs with hne
        · exact sealed_letters (by simpa using hsmallx)
        -- The nonterminal has the first and the last letter of its body.
        have hstr : symStr (H ++ [x.1]) (acc.length, 0) = x.1.flatMap (symStr H) := by
          rw [symStr_nt, ← hHlen, eval_snoc_self]
          rfl
        obtain ⟨f, hf, g, hg, hff, hgg⟩ := flatMap_ends (fun s hs => hm₁ s (hxm s hs)) hne
        have hfx := List.mem_of_mem_head? hf
        have hgx := List.mem_of_mem_getLast? hg
        have hf' : firstL (H ++ [x.1]) (acc.length, 0) = firstL H f := by rw [firstL, hstr, hff]
        have hg' : lastL (H ++ [x.1]) (acc.length, 0) = lastL H g := by rw [lastL, hstr, hgg]
        obtain ⟨-, ht₁, ht₂⟩ := trim_spec S.first S.last m
        have hxt : x = trim S.first S.last m := by rw [hx_def, popRule, ite_eq_left hkR]
        rw [← hxt] at ht₁ ht₂
        have hhead : ∀ s ∈ m.head?, s.2 = 0 → ∀ c, S.join.test (c, 1) (firstL H s, 1) = false :=
          fun s hs h0 => he.head s (head?_joinAll hS.pre.toProper s hs h0) h0
        have hlast : ∀ s ∈ m.getLast?, s.2 = 0 → ∀ c, S.join.test (lastL H s, 1) (c, 1) = false :=
          fun s hs h0 => he.last s (getLast?_joinAll hS.pre.toProper s hs h0) h0
        rw [← hm_def, ← hx, allSyms] at hm₂
        rw [← hx, allSyms] at ht₁ hhead hlast
        refine sealed_ends ?_ rfl ?_ ?_
        · rw [hstr]
          exact fun h => hm₁ f (hxm f hfx) (List.flatMap_eq_nil_iff.mp h f hfx)
        · rw [hf']
          have hf'' : f ∈ (x.1 ++ x.2.2).head? := by simp [Option.mem_def.mp hf]
          rw [List.append_assoc] at hm₂ ht₁ hhead
          rcases ht₁ with ⟨s, hs, hs0, hsp⟩ | ⟨hs, hs'⟩
          · refine Or.inl ⟨s, hs, hs0, Bool.eq_false_iff.mpr fun h => ?_⟩
            have := (List.isChain_append.mp hm₂).2.2 s (by simp [hs]) f hf''
            simp [(this (by rwa [crosses, lastL_letter H hs0])).2.1] at hsp
          · refine Or.inr ⟨hs, ?_⟩
            rw [hs, List.nil_append] at hs' hhead
            by_cases h0 : f.2 = 0
            · exact hhead f hf'' h0
            · rw [firstL_letter H h0]
              exact hS.first _ (hs' f hf'' h0)
        · rw [hg']
          rcases ht₂ with ⟨s, hs, hs0, hsq⟩ | ⟨hs, hs'⟩
          · refine Or.inl ⟨s, hs, hs0, Bool.eq_false_iff.mpr fun h => ?_⟩
            have := (List.isChain_append.mp hm₂).2.2 g (by simp [Option.mem_def.mp hg]) s
              (by simp [hs])
            simp [(this (by rwa [crosses, firstL_letter H hs0])).2.2] at hsq
          · refine Or.inr ⟨hs, ?_⟩
            rw [hs, List.append_nil] at hs' hlast
            by_cases h0 : g.2 = 0
            · exact hlast g (by simp [Option.mem_def.mp hg]) h0
            · rw [lastL_letter H h0]
              exact hS.last _ (hs' g hg h0)

/-! ### Phases -/

/-- **A phase of recompression** by the scheme `S`: move letters out of the rules below `R`, then
compress the grammar. -/
def phase (S : Scheme) (R : ℕ) (G : Grammar) : Grammar := compress S.join (popGrammar S R G)

theorem length_phase (S : Scheme) (R : ℕ) (G : Grammar) : (phase S R G).length = G.length := by
  rw [phase, length_compress, length_popGrammar]

private theorem popGrammar_refs {S : Scheme} (hS : S.Sound) {R : ℕ} {G : Grammar}
    (hG : RefsBelow R G) {k : ℕ} {s : Sym} (hs : s ∈ (popGrammar S R G).getD k []) (h0 : s.2 = 0) :
    s.1 < k ∧ s.1 < R := by
  by_cases hk : k < (popData S R G).length
  · refine (uncrossed_popData hS hG).refs k hk s ?_ h0
    simpa [popGrammar, List.getD_eq_getElem?_getD, hk] using hs
  · rw [List.getD_eq_default _ _ (by simpa [popGrammar] using hk)] at hs
    simp at hs

/-- **After a phase, every nonterminal names an earlier rule below `R`.** -/
theorem phase_refs {S : Scheme} (hS : S.Sound) {R : ℕ} {G : Grammar} (hG : RefsBelow R G) {k : ℕ}
    {s : Sym} (hs : s ∈ (phase S R G).getD k []) (h0 : s.2 = 0) : s.1 < k ∧ s.1 < R :=
  popGrammar_refs hS hG (mem_of_mem_getD_compress hS.join hs h0) h0

theorem refsBelow_phase {S : Scheme} (hS : S.Sound) {R : ℕ} {G : Grammar} (hG : RefsBelow R G) :
    RefsBelow R (phase S R G) := fun _ _ _ hs h0 => Or.inl (phase_refs hS hG hs h0).2

/-- **A phase compresses the strings of the rules from `R` on.** Let `S` be a sound scheme, let the
nonterminals of `G` name only rules below `R` or later rules, and let the joiner of `S` join whole
powers for all letter symbols of `G`, and for a symbol joined by `S.pre` when it does so for its two
parts. Then for `k ≥ R` the string of rule `k` after the phase is the compressed string of rule `k`
of `G`. -/
theorem eval_phase {S : Scheme} (hS : S.Sound) {R : ℕ} {G : Grammar} (hG : RefsBelow R G)
    (hp : ∀ b ∈ G, ∀ s ∈ b, S.join.Power s)
    (hpre : ∀ s t, S.pre.test s t = true → S.join.Power s → S.join.Power t →
      S.join.Power (S.pre.glue s t)) {k : ℕ} (hk : R ≤ k) :
    eval (phase S R G) k = recode S.join (eval G k) := by
  have h := uncrossed_popData hS hG
  have hbody : ∀ i < (popGrammar S R G).length, ∃ x ∈ popData S R G,
      (popGrammar S R G).getD i [] = x.1 := fun i hi => by
    rw [popGrammar, List.length_map] at hi
    exact ⟨_, List.getElem_mem hi, by simp [popGrammar, List.getD_eq_getElem?_getD, hi]⟩
  rw [phase, eval_compress hS.join (fun i _ s hs h0 => (popGrammar_refs hS hG hs h0).1)
    (fun i hi => ?_) (fun i hi s hs => ?_), eval_popGrammar hS.pre G hk]
  · obtain ⟨x, hx, hi⟩ := hbody i hi
    rw [hi]
    exact h.sep x hx
  · obtain ⟨x, hx, hi⟩ := hbody i hi
    rw [hi] at hs
    exact forall_mem_popData hpre hp x hx s (List.mem_append_left _ (List.mem_append_right _ hs))

end Cslib.Complexity.StraightLine.Recompression
