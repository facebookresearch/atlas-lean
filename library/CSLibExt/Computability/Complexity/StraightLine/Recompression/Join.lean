/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Joining adjacent letter symbols
-/
module

public import CSLibExt.Computability.Complexity.StraightLine.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Nat.Pairing

/-!
# Joining adjacent letter symbols

A `Joiner` says which adjacent letter symbols are joined, and into which symbol. `joinAll j b` joins
the symbols of a list from the right, and `tokens j w` joins the letters of a string `w`, which
splits `w` into tokens. `compress j G` joins the symbols in the bodies of a grammar and makes a new
letter of every resulting letter symbol. When the letters on both sides of every nonterminal are not
to be joined, this replaces the string of every rule by the letters that name its tokens
(`eval_compress`).
-/

@[expose] public section

namespace Cslib.Complexity.StraightLine.Recompression

/-! ### Joining symbols -/

/-- **Joiners**: `test s t` says whether the adjacent symbols `s` and `t` are joined, and `glue s t`
is the symbol that they are joined into. -/
structure Joiner where
  /-- Whether two adjacent symbols are joined. -/
  test : Sym → Sym → Bool
  /-- The symbol that two adjacent symbols are joined into. -/
  glue : Sym → Sym → Sym

/-- **Proper joiners** join only letter symbols, into a letter symbol with the letter of the first
one, and join two symbols only if they join the single letters of these symbols. -/
structure Joiner.Proper (j : Joiner) : Prop where
  fst_ne : ∀ {s t}, j.test s t = true → s.2 ≠ 0
  snd_ne : ∀ {s t}, j.test s t = true → t.2 ≠ 0
  glue_ne : ∀ {s t}, j.test s t = true → (j.glue s t).2 ≠ 0
  glue_fst : ∀ {s t}, j.test s t = true → (j.glue s t).1 = s.1
  single : ∀ {s t}, j.test s t = true → j.test (s.1, 1) (t.1, 1) = true

/-- Putting the symbol `s` in front of a list, joined with the first symbol of the list if `j` joins
the two. -/
def joinCons (j : Joiner) (s : Sym) : List Sym → List Sym
  | [] => [s]
  | t :: m => if j.test s t then j.glue s t :: m else s :: t :: m

/-- **Joining the symbols of a list**, from the right. -/
def joinAll (j : Joiner) (b : List Sym) : List Sym := b.foldr (joinCons j) []

theorem joinAll_cons (j : Joiner) (s : Sym) (b : List Sym) :
    joinAll j (s :: b) = joinCons j s (joinAll j b) := rfl

theorem joinCons_cons (j : Joiner) (s t : Sym) (m : List Sym) :
    joinCons j s (t :: m) = if j.test s t then j.glue s t :: m else s :: t :: m := rfl

private theorem joinCons_append (j : Joiner) (s : Sym) {l : List Sym} (hl : l ≠ []) (m : List Sym) :
    joinCons j s (l ++ m) = joinCons j s l ++ m := by
  obtain ⟨t, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  rw [List.cons_append, joinCons_cons, joinCons_cons]
  split_ifs <;> rfl

variable {j : Joiner}

theorem exists_joinCons (hj : j.Proper) (s : Sym) (m : List Sym) :
    ∃ ℓ m', joinCons j s m = (s.1, ℓ) :: m' ∧ (ℓ = 0 ↔ s.2 = 0) := by
  rcases m with _ | ⟨t, m⟩
  · exact ⟨s.2, [], rfl, Iff.rfl⟩
  · rw [joinCons_cons]
    split_ifs with h
    · exact ⟨(j.glue s t).2, m, by rw [← hj.glue_fst h], by simp [hj.glue_ne h, hj.fst_ne h]⟩
    · exact ⟨s.2, t :: m, rfl, Iff.rfl⟩

/-- **Every property of symbols kept by joining** passes from the symbols of a list to the symbols
of the joined list. -/
theorem forall_mem_joinAll {P : Sym → Prop} (hP : ∀ s t, j.test s t = true → P s → P t →
    P (j.glue s t)) : ∀ {b : List Sym}, (∀ s ∈ b, P s) → ∀ s ∈ joinAll j b, P s
  | [], _ => by simp [joinAll]
  | s :: b, h => by
    obtain ⟨hs, hb⟩ := List.forall_mem_cons.mp h
    have ih := forall_mem_joinAll hP hb
    rw [joinAll_cons]
    generalize joinAll j b = l at ih
    rcases l with _ | ⟨t, m⟩
    · simpa [joinCons] using hs
    · obtain ⟨ht, hm⟩ := List.forall_mem_cons.mp ih
      rw [joinCons_cons]
      split_ifs with hst
      · exact List.forall_mem_cons.mpr ⟨hP s t hst hs ht, hm⟩
      · exact List.forall_mem_cons.mpr ⟨hs, ih⟩

/-- The nonterminals of a joined list are symbols of the list. -/
theorem mem_of_mem_joinAll (hj : j.Proper) {b : List Sym} {s : Sym} (hs : s ∈ joinAll j b)
    (h0 : s.2 = 0) : s ∈ b :=
  forall_mem_joinAll (P := fun s => s.2 = 0 → s ∈ b)
    (fun _ _ h _ _ h0 => absurd h0 (hj.glue_ne h)) (fun _ hs _ => hs) s hs h0

theorem head?_joinAll (hj : j.Proper) : ∀ {b : List Sym}, ∀ s ∈ (joinAll j b).head?,
    s.2 = 0 → s ∈ b.head?
  | [], s, hs, _ => by simp [joinAll] at hs
  | t :: b, s, hs, h0 => by
    obtain ⟨ℓ, m, hm, hℓ⟩ := exists_joinCons hj t (joinAll j b)
    obtain rfl : (t.1, ℓ) = s := by simpa [joinAll_cons, hm] using hs
    obtain ⟨x, k⟩ := t
    obtain rfl : ℓ = 0 := h0
    obtain rfl : k = 0 := hℓ.mp rfl
    rfl

theorem getLast?_joinAll (hj : j.Proper) : ∀ {b : List Sym}, ∀ s ∈ (joinAll j b).getLast?,
    s.2 = 0 → s ∈ b.getLast?
  | [], s, hs, _ => by simp [joinAll] at hs
  | [t], s, hs, _ => by simpa [joinAll, joinCons] using hs
  | t :: u :: b, s, hs, h0 => by
    have ih := getLast?_joinAll hj (b := u :: b) s
    obtain ⟨ℓ, m, hm, -⟩ := exists_joinCons hj u (joinAll j b)
    rw [joinAll_cons, joinAll_cons, hm, joinCons] at hs
    rw [joinAll_cons, hm] at ih
    rw [List.getLast?_cons_cons]
    split_ifs at hs with h
    · rcases m with _ | ⟨v, m⟩
      · obtain rfl : j.glue t (u.1, ℓ) = s := by simpa using hs
        exact absurd h0 (hj.glue_ne h)
      · exact ih (by simpa [List.getLast?_cons_cons] using hs) h0
    · exact ih (by simpa [List.getLast?_cons_cons] using hs) h0

theorem length_joinAll_le (j : Joiner) : ∀ b : List Sym, (joinAll j b).length ≤ b.length
  | [] => le_rfl
  | s :: b => by
    have ih := length_joinAll_le j b
    rw [joinAll_cons]
    generalize joinAll j b = l at ih
    rcases l with _ | ⟨t, m⟩
    · simp [joinCons]
    · rw [joinCons_cons]
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

theorem countP_joinAll_le (hj : j.Proper) : ∀ b : List Sym,
    (joinAll j b).countP (fun s => s.2 = 0) ≤ b.countP (fun s => s.2 = 0)
  | [] => le_rfl
  | s :: b => by
    have ih := countP_joinAll_le hj b
    rw [joinAll_cons]
    generalize joinAll j b = l at ih
    rcases l with _ | ⟨t, m⟩
    · simp only [joinCons, List.countP_cons, List.countP_nil]
      omega
    · rw [joinCons_cons]
      split_ifs with h
      · simp only [List.countP_cons, hj.glue_ne h, hj.fst_ne h, hj.snd_ne h, decide_false,
          Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact ih
      · rw [List.countP_cons, List.countP_cons (l := b)]
        omega

/-! ### The tokens of a string -/

/-- **The tokens of a string**: its letters, joined from the right. -/
def tokens (j : Joiner) (w : List ℕ) : List Sym := joinAll j (w.map fun a => (a, 1))

theorem tokens_cons (j : Joiner) (a : ℕ) (w : List ℕ) :
    tokens j (a :: w) = joinCons j (a, 1) (tokens j w) := rfl

private theorem exists_tokens_cons (hj : j.Proper) (a : ℕ) (w : List ℕ) :
    ∃ ℓ m, tokens j (a :: w) = (a, ℓ) :: m :=
  let ⟨ℓ, m, h, _⟩ := exists_joinCons hj (a, 1) (tokens j w)
  ⟨ℓ, m, h⟩

/-- **The tokens of a concatenation.** When the last letter of `u` and the first letter of `v` are
not joined, the tokens of `u ++ v` are those of `u` followed by those of `v`. -/
theorem tokens_append (hj : j.Proper) : ∀ {u v : List ℕ},
    (∀ a ∈ u.getLast?, ∀ b ∈ v.head?, j.test (a, 1) (b, 1) = false) →
    tokens j (u ++ v) = tokens j u ++ tokens j v
  | [], _, _ => rfl
  | [a], [], _ => rfl
  | [a], b :: v, h => by
    obtain ⟨ℓ, m, hm⟩ := exists_tokens_cons hj b v
    have hab : j.test (a, 1) (b, ℓ) = false := Bool.eq_false_iff.mpr fun hab =>
      Bool.false_ne_true ((h a rfl b rfl).symm.trans (hj.single hab))
    rw [List.singleton_append, tokens_cons, hm, joinCons, hab]
    rfl
  | a :: c :: u, v, h => by
    obtain ⟨ℓ, m, hm⟩ := exists_tokens_cons hj c u
    rw [List.cons_append, tokens_cons, tokens_append hj (u := c :: u)
      (by simpa [List.getLast?_cons_cons] using h), joinCons_append j _ (by simp [hm])]
    rfl

/-- **Tokens determine the string**, for a joiner whose symbols stand for strings: a letter for
itself, and a joined symbol for the strings of its two parts together. -/
theorem tokens_injective {word : Sym → List ℕ} (h₁ : ∀ a, word (a, 1) = [a])
    (h₂ : ∀ s t, j.test s t = true → word (j.glue s t) = word s ++ word t) :
    Function.Injective (tokens j) := by
  have h : ∀ w : List ℕ, (tokens j w).flatMap word = w := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [tokens_cons]
      rcases hw : tokens j w with _ | ⟨t, m⟩ <;> rw [hw] at ih
      · simp [joinCons, h₁, ← ih]
      · rw [joinCons_cons]
        split_ifs with hs
        · rw [List.flatMap_cons, h₂ _ _ hs, h₁, List.append_assoc, ← List.flatMap_cons, ih]
          rfl
        · rw [List.flatMap_cons, ih, h₁]
          rfl
  exact fun u v huv => by rw [← h u, huv, h v]

/-! ### Compressing grammars -/

/-- The first letter of the string of a symbol. -/
def firstL (G : Grammar) (s : Sym) : ℕ := (symStr G s).headD 0

/-- The last letter of the string of a symbol. -/
def lastL (G : Grammar) (s : Sym) : ℕ := (symStr G s).getLastD 0

theorem firstL_letter (G : Grammar) {s : Sym} (hs : s.2 ≠ 0) : firstL G s = s.1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
  simp [firstL, symStr_letter G hs, hk, List.replicate_succ]

theorem lastL_letter (G : Grammar) {s : Sym} (hs : s.2 ≠ 0) : lastL G s = s.1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs
  simp [lastL, symStr_letter G hs, hk, List.getLastD_eq_getLast?, List.getLast?_replicate]

/-- Whether the last letter of the string of `s` is joined with the first letter of the string of
`t`. -/
def crosses (j : Joiner) (G : Grammar) (s t : Sym) : Bool :=
  j.test (lastL G s, 1) (firstL G t, 1)

/-- **Separated bodies.** All symbols of `b` have nonempty strings, and letters are joined across
the boundary of two adjacent symbols only when both are letter symbols. -/
def Separated (j : Joiner) (G : Grammar) (b : List Sym) : Prop :=
  (∀ s ∈ b, symStr G s ≠ []) ∧ b.IsChain fun s t => crosses j G s t = true → s.2 ≠ 0 ∧ t.2 ≠ 0

/-- **Whole powers.** Joining `ℓ` letters `a` one by one to the tokens of a string has the effect of
joining the symbol `(a, ℓ)`. -/
def Joiner.Power (j : Joiner) (s : Sym) : Prop :=
  s.2 ≠ 0 → ∀ w, tokens j (List.replicate s.2 s.1 ++ w) = joinCons j s (tokens j w)

private theorem flatMap_joinAll (hj : j.Proper) {G : Grammar} {φ : Sym → List Sym}
    (h₀ : ∀ s, s.2 ≠ 0 → φ s = [s]) : ∀ {b : List Sym}, Separated j G b →
      (∀ s ∈ b, s.2 = 0 → φ s = tokens j (symStr G s)) → (∀ s ∈ b, j.Power s) →
      (joinAll j b).flatMap φ = tokens j (b.flatMap (symStr G))
  | [], _, _, _ => rfl
  | s :: b, ⟨hne, hc⟩, hφ, hp => by
    obtain ⟨hs, hb⟩ := List.forall_mem_cons.mp hne
    obtain ⟨hφs, hφb⟩ := List.forall_mem_cons.mp hφ
    obtain ⟨hps, hpb⟩ := List.forall_mem_cons.mp hp
    have ih := flatMap_joinAll hj h₀ ⟨hb, hc.tail⟩ hφb hpb
    rw [joinAll_cons, List.flatMap_cons]
    rcases b with _ | ⟨t, b⟩
    · by_cases h : s.2 = 0
      · simp [joinAll, joinCons, hφs h]
      · rw [symStr_letter G h, hps h]
        simp [joinAll, joinCons, tokens, h₀ s h]
    · obtain ⟨hst, -⟩ := List.isChain_cons_cons.mp hc
      obtain ⟨ℓ, m, hm, hℓ⟩ := exists_joinCons hj t (joinAll j b)
      -- The string after `s`, and its first letter.
      obtain ⟨y, w, hw⟩ : ∃ y w, (t :: b).flatMap (symStr G) = y :: w ∧ firstL G t = y := by
        obtain ⟨y, v, hv⟩ := List.exists_cons_of_ne_nil (hb t (by simp))
        exact ⟨y, v ++ b.flatMap (symStr G), by rw [List.flatMap_cons, hv]; rfl,
          by simp [firstL, hv]⟩
      obtain ⟨hw, hy⟩ := hw
      rw [joinAll_cons, hm] at ih ⊢
      by_cases h : s.2 = 0
      · have e : joinCons j s ((t.1, ℓ) :: m) = s :: (t.1, ℓ) :: m := by
          rw [joinCons, ite_eq_right fun ht => hj.fst_ne ht h]
        rw [e, List.flatMap_cons, ih, hφs h, tokens_append hj]
        intro x hx y' hy'
        obtain rfl : y = y' := by simpa [hw] using hy'
        have hx' : lastL G s = x := by
          rw [lastL, List.getLastD_eq_getLast?, Option.mem_def.mp hx]
          rfl
        exact Bool.eq_false_iff.mpr fun hxy => (hst (by rwa [crosses, hx', hy])).1 h
      · rw [symStr_letter G h, hps h]
        by_cases ht : t.2 = 0
        · obtain ⟨ℓ', m', hm'⟩ := exists_tokens_cons hj y w
          have e : joinCons j s ((t.1, ℓ) :: m) = s :: (t.1, ℓ) :: m := by
            rw [joinCons, ite_eq_right fun h' => hj.snd_ne h' (hℓ.mpr ht)]
          rw [e, List.flatMap_cons, ih, h₀ s h, hw, hm', joinCons, ite_eq_right fun h' =>
            (hst (by rw [crosses, lastL_letter G h, hy]; exact hj.single h')).2 ht]
          rfl
        · have ht' : ((t.1, ℓ) : Sym).2 ≠ 0 := fun h' => ht (hℓ.mp h')
          rw [List.flatMap_cons, h₀ _ ht'] at ih
          rw [← ih, List.singleton_append, joinCons_cons, joinCons_cons]
          split_ifs with h'
          · rw [List.flatMap_cons, h₀ _ (hj.glue_ne h')]
            rfl
          · rw [List.flatMap_cons, List.flatMap_cons, h₀ s h, h₀ _ ht']
            rfl

/-- Making a letter of a letter symbol: the symbol `(a, ℓ)` becomes the single letter
`Nat.pair a ℓ`, and a nonterminal stays. -/
def nameSym (s : Sym) : Sym := if s.2 = 0 then s else (Nat.pair s.1 s.2, 1)

/-- **Compressing a grammar.** In every body, letter symbols are joined by `j`, and every letter
symbol `(a, ℓ)` that results becomes the single letter `Nat.pair a ℓ`. -/
def compress (j : Joiner) (G : Grammar) : Grammar := G.map fun b => (joinAll j b).map nameSym

/-- **Compressing a string**: the letters `Nat.pair a ℓ` naming its tokens `(a, ℓ)`. -/
def recode (j : Joiner) (w : List ℕ) : List ℕ := (tokens j w).map fun s => Nat.pair s.1 s.2

theorem recode_injective (h : Function.Injective (tokens j)) : Function.Injective (recode j) :=
  fun u v huv => h (List.map_injective_iff.mpr (fun s t hst => by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.mp hst
    exact Prod.ext h₁ h₂) huv)

private theorem getD_compress (j : Joiner) (G : Grammar) (k : ℕ) :
    (compress j G).getD k [] = (joinAll j (G.getD k [])).map nameSym := by
  simp only [compress, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases G[k]? <;> rfl

theorem length_compress (j : Joiner) (G : Grammar) : (compress j G).length = G.length :=
  List.length_map _

/-- The nonterminals of a compressed body are symbols of the body. -/
theorem mem_of_mem_getD_compress (hj : j.Proper) {G : Grammar} {k : ℕ} {s : Sym}
    (hs : s ∈ (compress j G).getD k []) (h0 : s.2 = 0) : s ∈ G.getD k [] := by
  rw [getD_compress] at hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  by_cases h : t.2 = 0
  · simpa [nameSym, h] using mem_of_mem_joinAll hj ht h
  · simp [nameSym, h] at h0

/-- **Compressing a grammar compresses the string of every rule**, if every rule names only earlier
rules, all bodies are separated, and `j` joins whole powers for all letter symbols of the
grammar. -/
theorem eval_compress (hj : j.Proper) {G : Grammar} (hG : RefsEarlier G)
    (hsep : ∀ k < G.length, Separated j G (G.getD k []))
    (hp : ∀ k < G.length, ∀ s ∈ G.getD k [], j.Power s) (k : ℕ) :
    eval (compress j G) k = recode j (eval G k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < G.length
    · have hG' : RefsEarlier (compress j G) := fun i hi s hs h0 =>
        hG i (by rwa [length_compress] at hi) s (mem_of_mem_getD_compress hj hs h0) h0
      rw [eval_eq_flatMap hG' (by rwa [length_compress]), eval_eq_flatMap hG hk, getD_compress,
        recode, ← flatMap_joinAll hj (φ := fun s => if s.2 = 0 then tokens j (symStr G s) else [s])
          (fun s hs => by simp [hs]) (hsep k hk) (fun s _ hs => by simp [hs]) (hp k hk),
        List.flatMap_map, List.map_flatMap]
      refine List.flatMap_congr fun s hs => ?_
      by_cases h0 : s.2 = 0
      · have hx := hG k hk s (mem_of_mem_joinAll hj hs h0) h0
        obtain ⟨x, ℓ⟩ := s
        obtain rfl : ℓ = 0 := h0
        simpa [nameSym, symStr_nt, recode] using ih x hx
      · simp [nameSym, h0, symStr_letter (compress j G) (s := (Nat.pair s.1 s.2, 1)) one_ne_zero]
    · rw [eval_of_length_le (by rw [length_compress]; omega), eval_of_length_le (by omega)]
      rfl

end Cslib.Complexity.StraightLine.Recompression
