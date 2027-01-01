/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.Tables

/-!
# A checker for case distinctions over multiplication tables

A case distinction over all multiplication tables of order `n` is given as a list of steps. The
checker keeps a stack of partial tables and applies each step to the first of them. A partial table
is split at an unknown entry, extended or refuted by associativity, discarded because another
numbering of the semigroup or of its opposite gives a smaller table, or treated by a criterion.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S : Type} [Semigroup S]

-- The entries of the table `f` in the cells `L`, read as the digits of a number in base `8`.
private def rank (f : ℕ → ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | k :: L => f k.1 k.2 * 8 ^ L.length + rank f L

private theorem rank_lt {f : ℕ → ℕ → ℕ} {L : List (ℕ × ℕ)} (h : ∀ k ∈ L, f k.1 k.2 < 8) :
    rank f L < 8 ^ L.length := by
  induction L with
  | nil => simp [rank]
  | cons k L ih =>
    have h1 := ih fun l hl => h l (List.mem_cons_of_mem _ hl)
    have h2 := h k List.mem_cons_self
    have h3 : f k.1 k.2 * 8 ^ L.length ≤ 7 * 8 ^ L.length := Nat.mul_le_mul_right _ (by omega)
    rw [rank, List.length_cons, pow_succ]
    omega

-- The sum of the entries of `f` in the cells `L`, weighted by decreasing powers of `8` that end
-- with `1`, is at most the corresponding sum for every multiplication table of `S` with the numbers
-- `1, …, n` and for the transpose of every such table.
@[no_expose] def Least (n : ℕ) (L : List (ℕ × ℕ)) (S : Type) [Semigroup S] (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ → ℕ → ℕ) (e : ℕ → S), Tab g n e → rank f L ≤ rank g L ∧
    rank f L ≤ rank (fun a b => g b a) L

-- In the rows and columns `1, …, n`, each known entry of `c` is equal to the entry of `f` in the
-- same place.
def Fits (n c : ℕ) (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → look c a b = 0 ∨ look c a b = f a b

-- All semigroups with a multiplication table `f`, for some numbering by `1, …, n`, that satisfies
-- `Least n L S f` and extends the known entries of `c` have a basis of identities in few letters.
def Good (n : ℕ) (L : List (ℕ × ℕ)) (c : ℕ) : Prop :=
  ∀ (S : Type) [Semigroup S] (f : ℕ → ℕ → ℕ) (e : ℕ → S), Tab f n e → Least n L S f → Fits n c f →
    FewLetterBased S

-- If `Good n L 0` holds for some list `L` of cells, where the table `0` has no known entries, then
-- every semigroup with `n > 0` elements has a basis of identities in few letters.
theorem fewLetterBased_of_good [Finite S] {n : ℕ} {L : List (ℕ × ℕ)} (hn : Nat.card S = n)
    (h0 : 0 < n) (h : Good n L 0) : FewLetterBased S := by
  classical
  have hfits : ∀ f, Fits n 0 f := fun f a b _ _ _ _ => Or.inl (look_zero a b)
  have hex : ∃ r, ∃ (f : ℕ → ℕ → ℕ) (e : ℕ → S), Tab f n e ∧
      (r = rank f L ∨ r = rank (fun a b => f b a) L) := by
    obtain ⟨f, e, hf⟩ := exists_tab hn h0
    exact ⟨_, f, e, hf, Or.inl rfl⟩
  obtain ⟨f, e, hf, hr⟩ := Nat.find_spec hex
  have hmin : ∀ (g : ℕ → ℕ → ℕ) (e : ℕ → S), Tab g n e → Nat.find hex ≤ rank g L ∧
      Nat.find hex ≤ rank (fun a b => g b a) L := fun g e hg =>
    ⟨Nat.find_min' hex ⟨g, e, hg, Or.inl rfl⟩, Nat.find_min' hex ⟨g, e, hg, Or.inr rfl⟩⟩
  rcases hr with hr | hr
  · exact h S f e hf (fun g e' hg => by rw [← hr]; exact hmin g e' hg) (hfits f)
  · refine FewLetterBased.of_mulOpposite (h Sᵐᵒᵖ (fun a b => f b a) _ hf.op (fun g e' hg => ?_)
      (hfits _))
    rw [← hr]
    exact (hmin _ _ hg.unop).symm

/-! ### Renumbering -/

-- The entry of `c` whose row and column are the digits of `s` at the row and the column of `k`, or
-- at the column and the row of `k` if `t` is true.
def moved (c s : ℕ) (t : Bool) (k : ℕ × ℕ) : ℕ :=
  bif t then look c (look s 0 k.2) (look s 0 k.1) else look c (look s 0 k.1) (look s 0 k.2)

-- Whether the table `c`, renumbered by the digits of `s` and transposed if `t` is true, has a
-- smaller entry than `c` in the first cell of `L` where the two differ, and both have only known
-- entries up to this cell. Here the digits of `s` and `s'` are assumed to describe inverse
-- permutations, as tested by `isPerm`.
def smaller (c s s' : ℕ) (t : Bool) (L : List (ℕ × ℕ)) : Bool :=
  L.foldr (fun k r => !Nat.beq (look c k.1 k.2) 0 && !Nat.beq (moved c s t k) 0 &&
    (Nat.blt (look s' 0 (moved c s t k)) (look c k.1 k.2) ||
      Nat.beq (look s' 0 (moved c s t k)) (look c k.1 k.2) && r)) false

-- Whether the digits of `s` and `s'` describe permutations of `1, …, n` that are inverse to each
-- other.
def isPerm (n s s' : ℕ) : Bool :=
  allN (fun a => Nat.ble 1 (look s 0 a) && Nat.ble (look s 0 a) n &&
    Nat.beq (look s' 0 (look s 0 a)) a && Nat.ble 1 (look s' 0 a) && Nat.ble (look s' 0 a) n &&
    Nat.beq (look s 0 (look s' 0 a)) a) n

private theorem isPerm_iff {n s s' : ℕ} (h : isPerm n s s' = true) :
    (∀ a, 1 ≤ a → a ≤ n → 1 ≤ look s 0 a ∧ look s 0 a ≤ n ∧ look s' 0 (look s 0 a) = a) ∧
      ∀ a, 1 ≤ a → a ≤ n → 1 ≤ look s' 0 a ∧ look s' 0 a ≤ n ∧ look s 0 (look s' 0 a) = a := by
  rw [isPerm, allN_iff] at h
  simp only [Bool.and_eq_true_iff, and_assoc, Nat.beq_eq, Nat.ble_eq] at h
  exact ⟨fun a h1 h2 => by obtain ⟨h3, h4, h5, -⟩ := h a h1 h2; exact ⟨h3, h4, h5⟩,
    fun a h1 h2 => by obtain ⟨-, -, -, h3, h4, h5⟩ := h a h1 h2; exact ⟨h3, h4, h5⟩⟩

private theorem rank_lt_of_smaller {n c s s' : ℕ} {t : Bool} {f : ℕ → ℕ → ℕ} (hf : Fits n c f)
    (hs : ∀ a, 1 ≤ a → a ≤ n → 1 ≤ look s 0 a ∧ look s 0 a ≤ n) {g : ℕ → ℕ → ℕ}
    (hg : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → g a b =
      look s' 0 (cond t (f (look s 0 b) (look s 0 a)) (f (look s 0 a) (look s 0 b))))
    (hg8 : ∀ a b, 1 ≤ a → a ≤ n → 1 ≤ b → b ≤ n → g a b < 8) (L : List (ℕ × ℕ))
    (hL : ∀ k ∈ L, 1 ≤ k.1 ∧ k.1 ≤ n ∧ 1 ≤ k.2 ∧ k.2 ≤ n) (h : smaller c s s' t L = true) :
    rank g L < rank f L := by
  induction L with
  | nil => exact absurd h (by simp [smaller])
  | cons k L ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hL k List.mem_cons_self
    have hL' : ∀ l ∈ L, 1 ≤ l.1 ∧ l.1 ≤ n ∧ 1 ≤ l.2 ∧ l.2 ≤ n := fun l hl =>
      hL l (List.mem_cons_of_mem _ hl)
    have e : smaller c s s' t (k :: L) =
      (!Nat.beq (look c k.1 k.2) 0 && !Nat.beq (moved c s t k) 0 &&
        (Nat.blt (look s' 0 (moved c s t k)) (look c k.1 k.2) ||
          Nat.beq (look s' 0 (moved c s t k)) (look c k.1 k.2) && smaller c s s' t L)) := rfl
    rw [e, Bool.and_eq_true_iff, Bool.and_eq_true_iff, Bool.not_iff_not, Bool.not_iff_not,
      Nat.beq_eq, Nat.beq_eq, Bool.or_eq_true_iff, Bool.and_eq_true_iff, Nat.beq_eq] at h
    obtain ⟨⟨h5, h6⟩, h⟩ := h
    have h7 : look c k.1 k.2 = f k.1 k.2 := (hf _ _ h1 h2 h3 h4).resolve_left h5
    have h8 : look s' 0 (moved c s t k) = g k.1 k.2 := by
      obtain ⟨h9, h10⟩ := hs k.1 h1 h2
      obtain ⟨h11, h12⟩ := hs k.2 h3 h4
      rw [hg _ _ h1 h2 h3 h4]
      congr 1
      cases t with
      | true => exact (hf _ _ h11 h12 h9 h10).resolve_left h6
      | false => exact (hf _ _ h9 h10 h11 h12).resolve_left h6
    rw [h7, h8] at h
    have h9 := rank_lt (f := g) (L := L) fun l hl => by
      obtain ⟨a1, a2, a3, a4⟩ := hL' l hl
      exact hg8 _ _ a1 a2 a3 a4
    rw [rank, rank]
    rcases h with h10 | ⟨h10, h⟩
    · have h11 : g k.1 k.2 + 1 ≤ f k.1 k.2 := Nat.le_of_ble_eq_true h10
      have h12 : (g k.1 k.2 + 1) * 8 ^ L.length ≤ f k.1 k.2 * 8 ^ L.length :=
        Nat.mul_le_mul_right _ h11
      rw [Nat.add_mul, one_mul] at h12
      omega
    · have h11 := ih hL' h
      rw [h10]
      omega

/-! ### The checker -/

-- A step of the checker: its kind and three numbers.
abbrev TableStep := ℕ × ℕ × ℕ × ℕ

-- The tables `upd c a b n, …, upd c a b 1`, in this order, on top of the stack `st`.
def push (n c a b : ℕ) (st : List ℕ) : List ℕ :=
  Nat.rec st (fun v l => upd c a b (Nat.succ v) :: l) n

-- Whether `i` is one of the numbers `1, …, n`.
def inRange (n i : ℕ) : Bool := Nat.ble 1 i && Nat.ble i n

-- Whether the steps `l` are all valid and leave an empty stack. Each step treats the first table on
-- the stack: kind `0` extends or removes it by the associativity of three elements, kind `1`
-- replaces it by its extensions at an unknown entry, kind `2` removes it if a renumbering of it or
-- of its transpose gives a smaller table, and any other kind removes it if the criterion `crit`
-- accepts it.
noncomputable def run (n : ℕ) (L : List (ℕ × ℕ)) (crit : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (l : List TableStep) : List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun st => List.rec true (fun _ _ _ => false) st)
    (fun k _ ih st => List.rec (motive := fun _ => Bool) false (fun c st _ =>
      bif Nat.beq k.1 0 then
        inRange n k.2.1 && inRange n k.2.2.1 && inRange n k.2.2.2 &&
          !Nat.beq (look c k.2.1 k.2.2.1) 0 && !Nat.beq (look c k.2.2.1 k.2.2.2) 0 &&
          (bif Nat.beq (look c (look c k.2.1 k.2.2.1) k.2.2.2) 0 then
            !Nat.beq (look c k.2.1 (look c k.2.2.1 k.2.2.2)) 0 &&
              ih (upd c (look c k.2.1 k.2.2.1) k.2.2.2
                (look c k.2.1 (look c k.2.2.1 k.2.2.2)) :: st)
          else bif Nat.beq (look c k.2.1 (look c k.2.2.1 k.2.2.2)) 0 then
            ih (upd c k.2.1 (look c k.2.2.1 k.2.2.2)
              (look c (look c k.2.1 k.2.2.1) k.2.2.2) :: st)
          else
            !Nat.beq (look c (look c k.2.1 k.2.2.1) k.2.2.2)
              (look c k.2.1 (look c k.2.2.1 k.2.2.2)) && ih st)
      else bif Nat.beq k.1 1 then
        inRange n k.2.1 && inRange n k.2.2.1 && Nat.beq (look c k.2.1 k.2.2.1) 0 &&
          ih (push n c k.2.1 k.2.2.1 st)
      else bif Nat.beq k.1 2 then
        isPerm n k.2.1 k.2.2.1 && smaller c k.2.1 k.2.2.1 (Nat.beq k.2.2.2 1) L && ih st
      else crit k.1 c k.2.1 k.2.2.1 k.2.2.2 && ih st) st) l

-- `inRange n i` is true if and only if `1 ≤ i ≤ n`.
theorem inRange_iff {n i : ℕ} : inRange n i = true ↔ 1 ≤ i ∧ i ≤ n := by
  rw [inRange, Bool.and_eq_true_iff, Nat.ble_eq, Nat.ble_eq]

private theorem mem_push {n c a b v : ℕ} {st : List ℕ} (h1 : 1 ≤ v) (h2 : v ≤ n) :
    upd c a b v ∈ push n c a b st := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e : push (n + 1) c a b st = upd c a b (n + 1) :: push n c a b st := rfl
    rw [e]
    by_cases hv : v = n + 1
    · rw [hv]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private theorem mem_push_of_mem {n c a b d : ℕ} {st : List ℕ} (h : d ∈ st) :
    d ∈ push n c a b st := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : push (n + 1) c a b st = upd c a b (n + 1) :: push n c a b st := rfl
    rw [e]
    exact List.mem_cons_of_mem _ ih

-- Let `n < 8`. If the table `c` fits `f` and its entry in row `a` and column `b ≤ n` is unknown,
-- then `c` still fits `f` after this entry is set to `f a b`, provided that `f a b < 8`.
private theorem Fits.upd {n c a b v : ℕ} {f : ℕ → ℕ → ℕ} (h : Fits n c f) (hn : n < 8) (hb : b ≤ n)
    (hv : v = f a b) (hv8 : v < 8) (hc : look c a b = 0) : Fits n (upd c a b v) f := by
  intro a' b' h1 h2 h3 h4
  rw [look_upd (by omega) (by omega) hv8 hc]
  by_cases h5 : a' = a ∧ b' = b
  · rw [ite_eq_left h5, h5.1, h5.2]
    exact Or.inr hv
  · rw [ite_eq_right h5]
    exact h a' b' h1 h2 h3 h4

private theorem Tab.least_false {n : ℕ} {f : ℕ → ℕ → ℕ} {e : ℕ → S} (h : Tab f n e)
    {L : List (ℕ × ℕ)} (hl : Least n L S f) (hn : n < 8)
    (hL : ∀ k ∈ L, 1 ≤ k.1 ∧ k.1 ≤ n ∧ 1 ≤ k.2 ∧ k.2 ≤ n) {c s s' : ℕ} {t : Bool} (hf : Fits n c f)
    (hp : isPerm n s s' = true) : smaller c s s' t L ≠ true := by
  intro hs
  obtain ⟨h1, h2⟩ := isPerm_iff hp
  have hg := h.relabel h1 h2
  have hs1 : ∀ a, 1 ≤ a → a ≤ n → 1 ≤ look s 0 a ∧ look s 0 a ≤ n := fun a a1 a2 =>
    ⟨(h1 a a1 a2).1, (h1 a a1 a2).2.1⟩
  cases t with
  | false =>
    have h3 := rank_lt_of_smaller hf hs1
      (g := fun a b => look s' 0 (f (look s 0 a) (look s 0 b))) (fun _ _ _ _ _ _ => rfl)
      (fun a b a1 a2 a3 a4 => (hg.le a b a1 a2 a3 a4).trans_lt hn) L hL hs
    exact absurd (hl _ _ hg).1 (by omega)
  | true =>
    have h3 := rank_lt_of_smaller hf hs1
      (g := fun a b => look s' 0 (f (look s 0 b) (look s 0 a))) (fun _ _ _ _ _ _ => rfl)
      (fun a b a1 a2 a3 a4 => (hg.le b a a3 a4 a1 a2).trans_lt hn) L hL hs
    exact absurd (hl _ _ hg).2 (by omega)

-- Let `n < 8`, let both coordinates of all cells in `L` lie between `1` and `n`, and let `crit`
-- accept only tables `c` with `Good n L c`. If the checker accepts the steps `l` for the stack
-- `st`, then `Good n L c` holds for all tables `c` in `st`.
theorem run_sound {n : ℕ} {L : List (ℕ × ℕ)} {crit : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hn : n < 8)
    (hL : ∀ k ∈ L, 1 ≤ k.1 ∧ k.1 ≤ n ∧ 1 ≤ k.2 ∧ k.2 ≤ n)
    (hcrit : ∀ i c a b d, crit i c a b d = true → Good n L c) (l : List TableStep) :
    ∀ st : List ℕ, run n L crit l st = true → ∀ c ∈ st, Good n L c := by
  induction l with
  | nil =>
    intro st h c hc
    cases st with
    | nil => simp at hc
    | cons d st => exact absurd h (by simp [run])
  | cons k l ih =>
    intro st h c hc
    cases st with
    | nil => simp at hc
    | cons c₀ st =>
      obtain ⟨i, a, b, d⟩ := k
      have e : run n L crit ((i, a, b, d) :: l) (c₀ :: st) =
        bif Nat.beq i 0 then
          inRange n a && inRange n b && inRange n d && !Nat.beq (look c₀ a b) 0 &&
            !Nat.beq (look c₀ b d) 0 &&
            (bif Nat.beq (look c₀ (look c₀ a b) d) 0 then
              !Nat.beq (look c₀ a (look c₀ b d)) 0 &&
                run n L crit l (upd c₀ (look c₀ a b) d (look c₀ a (look c₀ b d)) :: st)
            else bif Nat.beq (look c₀ a (look c₀ b d)) 0 then
              run n L crit l (upd c₀ a (look c₀ b d) (look c₀ (look c₀ a b) d) :: st)
            else
              !Nat.beq (look c₀ (look c₀ a b) d) (look c₀ a (look c₀ b d)) && run n L crit l st)
        else bif Nat.beq i 1 then
          inRange n a && inRange n b && Nat.beq (look c₀ a b) 0 &&
            run n L crit l (push n c₀ a b st)
        else bif Nat.beq i 2 then
          isPerm n a b && smaller c₀ a b (Nat.beq d 1) L && run n L crit l st
        else crit i c₀ a b d && run n L crit l st := rfl
      rw [e] at h
      have hrest : run n L crit l st = true → Good n L c₀ → Good n L c := fun h1 h2 => by
        rcases List.mem_cons.1 hc with rfl | hc
        · exact h2
        · exact ih st h1 c hc
      cases h1 : Nat.beq i 0 with
      | true =>
        rw [h1, Bool.cond_true] at h
        simp only [Bool.and_eq_true_iff, and_assoc, inRange_iff, Bool.not_iff_not, Nat.beq_eq] at h
        obtain ⟨a1, a2, b1, b2, d1, d2, hx, hy, h⟩ := h
        -- the two products in a semigroup whose table extends `c₀`
        have key : ∀ (S : Type) [Semigroup S] (f : ℕ → ℕ → ℕ) (e : ℕ → S), Tab f n e →
            Fits n c₀ f → look c₀ a b = f a b ∧ look c₀ b d = f b d ∧
              f (f a b) d = f a (f b d) ∧ (1 ≤ f a b ∧ f a b ≤ n) ∧ (1 ≤ f b d ∧ f b d ≤ n) :=
          fun S _ f e hf hfit => ⟨(hfit a b a1 a2 b1 b2).resolve_left hx,
            (hfit b d b1 b2 d1 d2).resolve_left hy, hf.assoc a1 a2 b1 b2 d1 d2,
            ⟨hf.pos a b a1 a2 b1 b2, hf.le a b a1 a2 b1 b2⟩,
            ⟨hf.pos b d b1 b2 d1 d2, hf.le b d b1 b2 d1 d2⟩⟩
        cases hu : Nat.beq (look c₀ (look c₀ a b) d) 0 with
        | true =>
          rw [hu, Bool.cond_true, Bool.and_eq_true_iff, Bool.not_iff_not, Nat.beq_eq] at h
          obtain ⟨hw', h⟩ := h
          have hu' := Nat.eq_of_beq_eq_true hu
          rcases List.mem_cons.1 hc with rfl | hc
          · intro S _ f e hf hl hfit
            obtain ⟨k1, k2, k3, k4, k5⟩ := key S f e hf hfit
            have k6 : look c a (look c b d) = f a (f b d) := by
              rw [k2] at hw' ⊢
              exact (hfit _ _ a1 a2 k5.1 k5.2).resolve_left hw'
            refine ih _ h _ List.mem_cons_self S f e hf hl (hfit.upd hn d2 ?_ ?_ hu')
            · rw [k6, k1, k3]
            · rw [k6]
              exact (hf.le _ _ a1 a2 k5.1 k5.2).trans_lt hn
          · exact ih _ h c (List.mem_cons_of_mem _ hc)
        | false =>
          have hu' : look c₀ (look c₀ a b) d ≠ 0 := fun h => by
            rw [h] at hu; exact absurd hu (by simp)
          cases hw : Nat.beq (look c₀ a (look c₀ b d)) 0 with
          | true =>
            rw [hu, hw, Bool.cond_false, Bool.cond_true] at h
            have hw' := Nat.eq_of_beq_eq_true hw
            rcases List.mem_cons.1 hc with rfl | hc
            · intro S _ f e hf hl hfit
              obtain ⟨k1, k2, k3, k4, k5⟩ := key S f e hf hfit
              have k6 : look c (look c a b) d = f (f a b) d := by
                rw [k1] at hu' ⊢
                exact (hfit _ _ k4.1 k4.2 d1 d2).resolve_left hu'
              refine ih _ h _ List.mem_cons_self S f e hf hl (hfit.upd hn ?_ ?_ ?_ hw')
              · rw [k2]
                exact k5.2
              · rw [k6, k2, k3]
              · rw [k6]
                exact (hf.le _ _ k4.1 k4.2 d1 d2).trans_lt hn
            · exact ih _ h c (List.mem_cons_of_mem _ hc)
          | false =>
            have hw' : look c₀ a (look c₀ b d) ≠ 0 := fun h => by
              rw [h] at hw; exact absurd hw (by simp)
            rw [hu, hw, Bool.cond_false, Bool.cond_false, Bool.and_eq_true_iff, Bool.not_iff_not,
              Nat.beq_eq] at h
            obtain ⟨huw, h⟩ := h
            refine hrest h fun S _ f e hf _ hfit => absurd ?_ huw
            obtain ⟨k1, k2, k3, k4, k5⟩ := key S f e hf hfit
            have k6 : look c₀ (look c₀ a b) d = f (f a b) d := by
              rw [k1] at hu' ⊢
              exact (hfit _ _ k4.1 k4.2 d1 d2).resolve_left hu'
            have k7 : look c₀ a (look c₀ b d) = f a (f b d) := by
              rw [k2] at hw' ⊢
              exact (hfit _ _ a1 a2 k5.1 k5.2).resolve_left hw'
            rw [k6, k7, k3]
      | false =>
        rw [h1, Bool.cond_false] at h
        cases h2 : Nat.beq i 1 with
        | true =>
          rw [h2, Bool.cond_true] at h
          simp only [Bool.and_eq_true_iff, and_assoc, inRange_iff, Nat.beq_eq] at h
          obtain ⟨a1, a2, b1, b2, h3, h⟩ := h
          rcases List.mem_cons.1 hc with rfl | hc
          · intro S _ f e hf hl hfit
            have h4 := hf.pos a b a1 a2 b1 b2
            have h5 := hf.le a b a1 a2 b1 b2
            exact ih _ h _ (mem_push h4 h5) S f e hf hl
              (hfit.upd hn b2 rfl (h5.trans_lt hn) h3)
          · exact ih _ h c (mem_push_of_mem hc)
        | false =>
          rw [h2, Bool.cond_false] at h
          cases h3 : Nat.beq i 2 with
          | true =>
            rw [h3, Bool.cond_true, Bool.and_eq_true_iff, Bool.and_eq_true_iff] at h
            exact hrest h.2 fun S _ f e hf hl hfit =>
              absurd h.1.2 (hf.least_false hl hn hL hfit h.1.1)
          | false =>
            rw [h3, Bool.cond_false, Bool.and_eq_true_iff] at h
            exact hrest h.2 (hcrit _ _ _ _ _ h.1)

end MathlibExt.Algebra.SemigroupIdentities.Internal
