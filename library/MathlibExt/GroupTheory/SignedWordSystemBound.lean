/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SignedWordSystem

/-!
# A computable size bound for solutions of signed word systems

The bound depends only on the number of rows and the total number of symbols. The input
must admit a solution with reduced sides; the bounded solution need not itself be reduced.
-/

@[expose] public section

set_option autoImplicit false

namespace SignedWordSystem

/-- All lists of length at most `n` whose entries belong to the list `l`. -/
def listsUpTo {β : Type*} (l : List β) : ℕ → List (List β)
  | 0 => [[]]
  | n + 1 => [] :: l.flatMap fun b => (listsUpTo l n).map (List.cons b)

theorem mem_listsUpTo {β : Type*} {l : List β} {n : ℕ} {u : List β} :
    u ∈ listsUpTo l n ↔ u.length ≤ n ∧ ∀ b ∈ u, b ∈ l := by
  induction n generalizing u with
  | zero => cases u <;> simp [listsUpTo]
  | succ n ih =>
    cases u with
    | nil => simp [listsUpTo]
    | cons b u =>
      simp only [listsUpTo, List.mem_cons, reduceCtorEq, List.mem_flatMap, List.mem_map,
        List.cons.injEq, false_or, List.length_cons, Nat.add_le_add_iff_right, forall_eq_or_imp]
      constructor
      · rintro ⟨c, hc, v, hv, rfl, rfl⟩
        exact (fun h => ⟨h.1, hc, h.2⟩) (ih.1 hv)
      · rintro ⟨hlen, hb, hu⟩
        exact ⟨b, hb, u, ih.2 ⟨hlen, hu⟩, rfl, rfl⟩

theorem primrec_listsUpTo {β : Type*} [Primcodable β] : Primrec₂ (listsUpTo (β := β)) := by
  have hstep : Primrec₂ fun (l : List β) (p : ℕ × List (List β)) =>
      [] :: l.flatMap fun b => p.2.map (List.cons b) :=
    (Primrec.list_cons.comp (Primrec.const [])
      (Primrec.list_flatMap Primrec.fst
        (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)).to₂
  refine (Primrec.nat_rec (Primrec.const [[]]) hstep).of_eq fun l n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [listsUpTo, ← ih]

variable {A B V : Type}

private def names (S : System A V) : List (A ⊕ V) :=
  S.flatMap fun e => (e.1 ++ e.2).map Prod.fst

private theorem names_length (S : System A V) : (names S).length ≤ size S := by
  induction S with
  | nil => exact le_rfl
  | cons e S ih =>
    simp only [names, List.flatMap_cons, List.length_append, List.length_map, size,
      List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem names_mem {S : System A V} {e : Side A V × Side A V} (he : e ∈ S)
    {x : (A ⊕ V) × Bool} (hx : x ∈ e.1 ++ e.2) : x.1 ∈ names S :=
  List.mem_flatMap.mpr ⟨e, he, List.mem_map.mpr ⟨x, hx, rfl⟩⟩

private theorem bounded_good {S : System A V} {σ : V → Word A} (h : Good σ S) :
    ∃ m : ℕ, ∃ τ, Good τ S ∧ ∀ i, (τ i).length ≤ m := by
  classical
  let τ : V → Word A := fun i => if Sum.inr i ∈ names S then σ i else []
  have hs (w : Side A V) (hw : ∀ x ∈ w, x.1 ∈ names S) : eval τ w = eval σ w := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      simp only [eval, List.flatMap_cons] at ih ⊢
      rw [ih (fun _ hx => hw _ (List.mem_cons_of_mem _ hx))]
      obtain ⟨a|i,b⟩ := x
      · rfl
      · have hi : Sum.inr i ∈ names S := hw _ List.mem_cons_self
        simp [read, τ, hi]
  let lens := (names S).map (Sum.elim (fun _ => 0) fun i => (σ i).length)
  refine ⟨lens.sum, τ, fun e he => ?_, fun i => ?_⟩
  · rw [hs e.1 (fun _ hx => names_mem he (List.mem_append_left _ hx)),
        hs e.2 (fun _ hx => names_mem he (List.mem_append_right _ hx))]
    exact h e he
  · dsimp [τ]
    split
    · rename_i hi
      have hm : (σ i).length ∈ lens := List.mem_map.mpr ⟨.inr i, hi, rfl⟩
      obtain ⟨l, r, he⟩ := List.append_of_mem hm
      rw [he, List.sum_append, List.sum_cons]
      omega
    · exact Nat.zero_le _

private def renameLetter (f : A ⊕ V → ℕ) (x : (A ⊕ V) × Bool) : (ℕ ⊕ ℕ) × Bool :=
  (x.1.map (fun a => f (.inl a)) (fun i => f (.inr i)), x.2)

private def renameSystem (f : A ⊕ V → ℕ) (S : System A V) : System ℕ ℕ :=
  S.map fun e => (e.1.map (renameLetter f), e.2.map (renameLetter f))

private theorem transport {f : A ⊕ V → ℕ} {S : System A V} {σ : V → Word A} {τ : ℕ → Word ℕ}
    {D : Type} (left : Word A → D) (right : Word ℕ → D)
    (he : ∀ w : Side A V, (∀ x ∈ w, x.1 ∈ names S) →
      left (eval σ w) = right (eval τ (w.map (renameLetter f)))) :
    (∀ e ∈ S, left (eval σ e.1) = left (eval σ e.2)) ↔
    (∀ e ∈ renameSystem f S, right (eval τ e.1) = right (eval τ e.2)) := by
  simp only [renameSystem, List.forall_mem_map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro h
  rw [he e.1 (fun _ hx => names_mem h (List.mem_append_left _ hx)),
      he e.2 (fun _ hx => names_mem h (List.mem_append_right _ hx))]

private theorem small_rename {f : A ⊕ V → ℕ} {g : ℕ → Option (A ⊕ V)} {S : System A V}
    (h : ∀ x ∈ names S, g (f x) = some x) (b : ℕ) : Small S b ↔ Small (renameSystem f S) b := by
  constructor
  · rintro ⟨σ, hs, hσ⟩
    let d : A → Word ℕ := fun a => [(f (.inl a), true)]
    let τ : ℕ → Word ℕ := fun i => match g i with
      | some (.inr j) => expand d (σ j)
      | _ => []
    refine ⟨τ, ?_, fun i => ?_⟩
    · have he (w : Side A V) (hw : ∀ x ∈ w, x.1 ∈ names S) :
          expand d (eval σ w) = eval τ (w.map (renameLetter f)) := by
        induction w with
        | nil => rfl
        | cons x w ih =>
          simp only [eval, List.map_cons, List.flatMap_cons] at ih ⊢
          rw [expand_append, ih (fun _ hx => hw _ (List.mem_cons_of_mem _ hx))]
          have hx := h _ (hw x List.mem_cons_self)
          obtain ⟨a|i,c⟩ := x
          · cases c <;> rfl
          · change expand d (orient c (σ i)) ++ _ = orient c (τ (f (.inr i))) ++ _
            change g (f (.inr i)) = _ at hx
            rw [expand_orient, show τ (f (.inr i)) = expand d (σ i) by simp [τ, hx]]
      exact (transport (S := S) (σ := σ) (τ := τ) (f := f) (expand d) id he).mp
        (fun e hm => congrArg _ (hs e hm))
    · unfold τ
      split
      · rename_i j _
        exact (expand_length d _ (r := 1) (fun _ => le_rfl)).trans (by simpa using hσ j)
      · exact Nat.zero_le _
  · rintro ⟨τ, ht, hτ⟩
    let d : ℕ → Word A := fun i => match g i with
      | some (.inl a) => [(a, true)]
      | _ => []
    let σ : V → Word A := fun i => expand d (τ (f (.inr i)))
    refine ⟨σ, ?_, fun i => ?_⟩
    · have he (w : Side A V) (hw : ∀ x ∈ w, x.1 ∈ names S) :
          eval σ w = expand d (eval τ (w.map (renameLetter f))) := by
        induction w with
        | nil => rfl
        | cons x w ih =>
          simp only [eval, List.map_cons, List.flatMap_cons] at ih ⊢
          rw [expand_append, ih (fun _ hx => hw _ (List.mem_cons_of_mem _ hx))]
          have hx := h _ (hw x List.mem_cons_self)
          obtain ⟨a|i,c⟩ := x
          · change g (f (.inl a)) = some (.inl a) at hx
            cases c <;> simp [expand, renameLetter, read, d, hx, orient, FreeGroup.invRev]
          · change orient c (expand d (τ (f (.inr i)))) ++ _ =
              expand d (orient c (τ (f (.inr i)))) ++ _
            rw [expand_orient]
      exact (transport (S := S) (σ := σ) (τ := τ) (f := f) id (expand d) he).mpr
        (fun e hm => congrArg _ (ht e hm))
    · have hd (i) : (d i).length ≤ 1 := by unfold d; split <;> simp
      exact (expand_length d _ hd).trans (by simpa using hτ (f (.inr i)))

private def pairs (l : List A) (k : List B) : List (A × B) :=
  l.flatMap fun a => k.map (Prod.mk a)

private theorem primrec_pairs [Primcodable A] [Primcodable B] :
    Primrec₂ (pairs (A := A) (B := B)) :=
  Primrec.list_flatMap Primrec.fst (Primrec.list_map (Primrec.snd.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

private theorem mem_pairs {l : List A} {k : List B} {a : A} {b : B} (ha : a ∈ l) (hb : b ∈ k) :
    (a,b) ∈ pairs l k := List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private def pool (n : ℕ) : List (System ℕ ℕ) :=
  let labels := (List.range n).map (Sum.inl : ℕ → ℕ ⊕ ℕ) ++ (List.range n).map Sum.inr
  let sides := listsUpTo (pairs labels [false, true]) n
  listsUpTo (pairs sides sides) n

private theorem primrec_pool : Primrec pool := by
  have hl : Primrec (fun n => (List.range n).map (Sum.inl : ℕ → ℕ ⊕ ℕ) ++
      (List.range n).map Sum.inr) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.list_range (Primrec.sumInl.comp Primrec.snd).to₂)
      (Primrec.list_map Primrec.list_range (Primrec.sumInr.comp Primrec.snd).to₂)
  have h := primrec_listsUpTo.comp (primrec_pairs.comp hl (Primrec.const [false, true])) Primrec.id
  exact primrec_listsUpTo.comp (primrec_pairs.comp h h) Primrec.id

private theorem representative (S : System A V) {n : ℕ} (hn : size S ≤ n) :
    ∃ T ∈ pool n, ∀ b, Small S b ↔ Small T b := by
  classical
  let f := fun a => (names S).idxOf a
  refine ⟨renameSystem f S, ?_, small_rename (g := fun i => (names S)[i]?)
    (fun _ hx => List.getElem?_idxOf hx)⟩
  have hlen : S.length ≤ size S := by
    clear hn f
    induction S with
    | nil => exact le_rfl
    | cons e S ih =>
      simp only [size, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      omega
  apply mem_listsUpTo.mpr
  refine ⟨by simpa [renameSystem] using hlen.trans hn, fun e he => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
  have hp' : p.1.length + p.2.length ≤ n := by
    obtain ⟨l,r,h⟩ := List.append_of_mem hp
    rw [size, h, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at hn
    omega
  have side (w : Side A V) (hw : ∀ x ∈ w, x.1 ∈ names S) (hwn : w.length ≤ n) :
      w.map (renameLetter f) ∈ listsUpTo (pairs ((List.range n).map (Sum.inl : ℕ → ℕ ⊕ ℕ) ++
        (List.range n).map Sum.inr) [false,true]) n := by
    refine mem_listsUpTo.mpr ⟨by simpa using hwn, fun y hy => ?_⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have hm : f x.1 ∈ List.range n := List.mem_range.mpr
      ((List.idxOf_lt_length_of_mem (hw _ hx)).trans_le ((names_length _).trans hn))
    apply mem_pairs
    · obtain ⟨a|i,b⟩ := x
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,hm,rfl⟩)
    · cases x.2 <;> simp
  exact mem_pairs (side p.1 (fun _ hx => names_mem hp (List.mem_append_left _ hx)) (by omega))
    (side p.2 (fun _ hx => names_mem hp (List.mem_append_right _ hx)) (by omega))

private theorem plateau (l : List A) (P : A → ℕ → Prop) (hm : ∀ a j, P a j → P a (j + 1)) :
    ∃ j ≤ l.length, ∀ a ∈ l, P a (j + 1) → P a j := by
  classical
  let s (j : ℕ) := l.toFinset.filter (fun a => P a j)
  by_contra! h
  have grow (j : ℕ) (hj : j ≤ l.length) : (s j).card < (s (j + 1)).card := by
    apply Finset.card_lt_card
    constructor
    · intro a ha
      obtain ⟨ha,hp⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨ha, hm a j hp⟩
    · obtain ⟨a, ha, hp, hn⟩ := h j hj
      exact fun hsub => hn (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ha, hp⟩))).2
  have low (j : ℕ) (hj : j ≤ l.length) : j ≤ (s j).card := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (grow j (by omega)))
  have high : (s (l.length + 1)).card ≤ l.length :=
    (Finset.card_filter_le _ _).trans (List.toFinset_card_le _)
  exact (low _ le_rfl).not_gt ((grow _ le_rfl).trans_le high)

/-- Uniform small solutions for systems admitting a solution with reduced evaluated sides. -/
theorem small_solutions : ∃ B : ℕ → ℕ, Computable B ∧
    ∀ {A V : Type} (S : System A V) (n : ℕ), size S ≤ n → (∃ σ, Good σ S) →
      ∃ τ, Solves τ S ∧ ∀ i, (τ i).length ≤ B n := by
  obtain ⟨C, hC, step⟩ := compression_step
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  refine ⟨fun n => (C n + 1) ^ (pool (100 * n)).length - 1, ?_, ?_⟩
  · exact (Primrec.nat_sub.comp (hpow.comp (Primrec.succ.comp hC) (Primrec.list_length.comp
      (primrec_pool.comp (Primrec.nat_mul.comp (Primrec.const 100) Primrec.id))))
      (Primrec.const 1)).to_comp
  intro A V S n hn hs
  let b (j : ℕ) := (C n + 1) ^ j - 1
  have mono : Monotone b := fun _ _ h => Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) h) 1
  obtain ⟨j, hj, stop⟩ := plateau (pool (100 * n)) (fun s i => Small s (b i))
    (fun _ _ h => h.mono (mono (Nat.le_succ _)))
  have all (m : ℕ) {D : Type} (T : System D V) (hw : width T ≤ n) (ht : size T ≤ 100 * n)
      (hg : ∃ σ, Good σ T ∧ ∀ i, (σ i).length ≤ m) : Small T (b j) := by
    induction m generalizing D with
    | zero =>
      obtain ⟨σ,hg,hm⟩ := hg
      exact ⟨σ, fun e he => (hg e he).1, fun i => (hm i).trans (Nat.zero_le _)⟩
    | succ m ih =>
      obtain ⟨E, U, hu, hsize, hgood, lift⟩ := step T n m hw ht hg
      obtain ⟨R, hr, he⟩ := representative T ht
      refine (he _).mpr (stop R hr ((he _).mp ((lift _ (ih U hu hsize hgood)).mono ?_)))
      have hp : 0 < (C n + 1) ^ j := Nat.pow_pos (Nat.succ_pos _)
      unfold b
      rw [Nat.sub_add_cancel hp, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm]
      omega
  obtain ⟨σ,hg⟩ := hs
  obtain ⟨m,hm⟩ := bounded_good hg
  exact (all m S ((width_le_size _).trans hn) (by omega) hm).mono (mono hj)

end SignedWordSystem
