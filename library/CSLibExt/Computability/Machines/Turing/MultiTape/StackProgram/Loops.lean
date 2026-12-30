/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.StackProgram.Moves

/-!
# Counted loops and output of stack programs

Programs of the language of `StackProgram` for unary counters, loops counted by a unary counter or
by the letters of the input, the increment of a binary counter, and the output of words and of
self-delimiting blocks, with their exact effect on stores.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Turing.MultiTapeTM.StackProgram

open _root_.Turing MetaMathlibExt.BitstringEncoding

variable {K σ : Type} [DecidableEq K] {x : List Bool} {B : ℕ}

/-! ### Repetitions -/

/-- The program that runs the programs `p 0, p 1, …, p (n - 1)` one after the other. -/
def rangeP (p : ℕ → Prog K σ) : ℕ → Prog K σ
  | 0 => skip
  | n + 1 => rangeP p n ;; p n

omit [DecidableEq K] in
/-- **Execution of a sequence.** Let `g 0, …, g n` be stores such that the program `p i` takes `g i`
to `g (i + 1)` for every `i < n`, the stacks of `g 0` having length at most `B`. Then `rangeP p n`,
which runs `p 0, …, p (n - 1)` one after the other, takes `g 0` to `g n`. All these executions keep
every stack of length at most `B`. -/
lemma exec_rangeP {p : ℕ → Prog K σ} (g : ℕ → Store K σ x) (n : ℕ) (h0 : (g 0).Fits B)
    (h : ∀ i < n, Exec x B (p i) (g i) (g (i + 1))) : Exec x B (rangeP p n) (g 0) (g n) := by
  induction n with
  | zero => exact exec_skip h0
  | succ n ih => exact .seq (ih fun i hi => h i (by omega)) (h n (by omega))

/-- The program that runs `p` once for every mark on the stack `a`: before each run it moves the top
of `a` to the auxiliary stack `b`, and when `a` is empty it moves all marks back. -/
def forEach (a b : K) (p : Prog K σ) : Prog K σ :=
  .loop (fun _ _ t => (t a).isSome) (moveOne a b ;; p) ;; moveAll b a

/-- **Loop over the marks of a stack.** Let `a ≠ b` be stacks and `S 0, S 1, …` stores in which `a`
holds `n` marks `true` and `b` is empty, the stacks of `S 0` having length at most `B`. Suppose that
for every `i < n` and all words `R` and `R'` of length at most `n` the program `p` takes `S i`, with
`R` on `a` and `R'` on `b` instead, to `S (i + 1)`, with the same words on `a` and `b`, provided
that the stacks of the former store have length at most `B`. Then `forEach a b p`, which runs `p`
once for every mark on `a`, takes `S 0` to `S n`. All these executions keep every stack of length at
most `B`. -/
lemma exec_forEach {a b : K} (hab : a ≠ b) {p : Prog K σ} (S : ℕ → Store K σ x) (n : ℕ)
    (ha : ∀ i, (S i).stk a = List.replicate n true) (hb : ∀ i, (S i).stk b = [])
    (h0 : (S 0).Fits B)
    (h : ∀ i < n, ∀ R R', R.length ≤ n → R'.length ≤ n → (((S i).set a R).set b R').Fits B →
      Exec x B p (((S i).set a R).set b R') (((S (i + 1)).set a R).set b R')) :
    Exec x B (forEach a b p) (S 0) (S n) := by
  have hself : ∀ i, ((S i).set a (List.replicate n true)).set b [] = S i := by
    intro i
    refine Store.ext rfl (funext fun k => ?_) rfl rfl
    by_cases hkb : k = b
    · subst hkb; simp [hb]
    · by_cases hka : k = a
      · subst hka; simp [hkb, ha]
      · simp [hkb, hka]
  have hnB : n ≤ B := by have h1 := h0 a; rwa [ha, List.length_replicate] at h1
  have hloop : ∀ m i, i + m = n →
      (((S i).set a (List.replicate m true)).set b (List.replicate i true)).Fits B →
      Exec x B (.loop (fun _ _ t => (t a).isSome) (moveOne a b ;; p))
        (((S i).set a (List.replicate m true)).set b (List.replicate i true))
        (((S n).set a []).set b (List.replicate n true)) := by
    intro m
    induction m with
    | zero =>
      intro i hi hF
      obtain rfl : i = n := by omega
      exact .loopF hF (by simp [Store.eval, hab])
    | succ m ih =>
      intro i hi hF
      have h1 := exec_moveOne hab hF (c := true) (l := List.replicate m true)
        (by simp [hab, List.replicate_succ]) (by simp; omega)
      have he : ((((S i).set a (List.replicate (m + 1) true)).set b (List.replicate i true)).set b
          (true :: (((S i).set a (List.replicate (m + 1) true)).set b
            (List.replicate i true)).stk b)).set a (List.replicate m true) =
              ((S i).set a (List.replicate m true)).set b (List.replicate (i + 1) true) := by
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hkb : k = b
        · subst hkb; simp [hab.symm, List.replicate_succ]
        · by_cases hka : k = a
          · subst hka; simp [hkb]
          · simp [hkb, hka]
      rw [he] at h1
      have h2 := h i (by omega) (List.replicate m true) (List.replicate (i + 1) true)
        (by simp; omega) (by simp; omega) h1.fits.2
      exact .loopT hF (by simp [Store.eval, hab, List.replicate_succ]) (.seq h1 h2)
        (ih (i + 1) (by omega) h2.fits.2)
  have h1 := hloop n 0 (by omega) (by rw [List.replicate_zero, hself]; exact h0)
  rw [List.replicate_zero, hself] at h1
  have h2 := exec_moveAll hab.symm h1.fits.2 (by simpa [hab] using hnB)
  refine .seq h1 (h2.congr rfl ?_)
  refine Store.ext rfl (funext fun k => ?_) rfl rfl
  by_cases hkb : k = b
  · subst hkb; simp [hb]
  · by_cases hka : k = a
    · subst hka; simp [hkb, ha]
    · simp [hkb, hka]

/-! ### Unary counters -/

/- Adding a multiple of one unary counter to another one, which empties the first one. -/
private def addMulP (a r : K) (c : ℕ) : Prog K σ :=
  .loop (fun _ _ t => (t a).isSome) (popP a ;; rangeP (fun _ => pushP r fun _ _ _ => true) c)

/-- On a store `S` whose stacks have length at most `B`, `c` runs of the program that pushes the
mark `true` on the stack `r` put `c` marks on top of `r` and change nothing else, every stack
staying of length at most `B`, if the length of `r` in `S` plus `c` is at most `B`. -/
lemma exec_pushMany {r : K} {S : Store K σ x} (hS : S.Fits B) (c : ℕ)
    (h : (S.stk r).length + c ≤ B) :
    Exec x B (rangeP (fun _ => pushP r fun _ _ _ => true) c) S
      (S.set r (List.replicate c true ++ S.stk r)) := by
  have h1 := exec_rangeP (B := B) (p := fun _ => pushP r fun _ _ _ => true)
    (fun i => S.set r (List.replicate i true ++ S.stk r)) c
    (hS.set (by simpa using hS r)) (fun i hi => by
      have h2 := exec_pushP (a := r) (f := fun _ _ _ => true)
        (S := S.set r (List.replicate i true ++ S.stk r)) (hS.set (by simp; omega))
        (by simp; omega)
      refine h2.congr rfl ?_
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hk : k = r
      · subst hk; simp [Store.eval, List.replicate_succ]
      · simp [hk])
  refine h1.congr (Store.ext rfl (funext fun k => ?_) rfl rfl) rfl
  by_cases hk : k = r
  · subst hk; simp
  · simp [hk]

private lemma exec_addMulP {a r : K} (har : a ≠ r) (c : ℕ) {S : Store K σ x} (hS : S.Fits B)
    {n m : ℕ} (ha : S.stk a = List.replicate n true) (hr : S.stk r = List.replicate m true)
    (h : m + c * n ≤ B) : Exec x B (addMulP a r c) S
      ((S.set r (List.replicate (m + c * n) true)).set a []) := by
  induction n generalizing S m with
  | zero =>
    have hT : ((S.set r (List.replicate (m + c * 0) true)).set a []) = S := by
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hka : k = a
      · subst hka; simp [ha]
      · by_cases hkr : k = r
        · subst hkr; simp [hka, hr]
        · simp [hka, hkr]
    rw [hT]
    exact .loopF hS (by simp [Store.eval, ha])
  | succ n ih =>
    have h1 := exec_popP (a := a) hS
    have hle : m + c ≤ m + c * (n + 1) := by
      have := Nat.le_mul_of_pos_right c (by omega : 0 < n + 1)
      omega
    have h2 := exec_pushMany (r := r) h1.fits.2 c (by simp [har.symm, hr]; omega)
    have h3 := ih (S := ((S.set a (S.stk a).tail).set r (List.replicate c true ++
        (S.set a (S.stk a).tail).stk r))) (m := m + c) h2.fits.2
      (by simp [har, ha]) (by simp [har.symm, hr, Nat.add_comm]) (by
        rw [Nat.mul_succ] at h; omega)
    refine .loopT hS (by simp [Store.eval, ha, List.replicate_succ]) (.seq h1 h2)
      (h3.congr rfl ?_)
    refine Store.ext rfl (funext fun k => ?_) rfl rfl
    by_cases hka : k = a
    · subst hka; simp
    · by_cases hkr : k = r
      · subst hkr
        simp only [Store.set_stk, hka, ↓reduceIte]
        congr 1
        ring
      · simp [hka, hkr]

/-- The program that multiplies the number of marks `true` on the stack `a` by the constant `c`,
with the help of a stack `t` that must be empty at the start. -/
@[no_expose] def mulP (a t : K) (c : ℕ) : Prog K σ := addMulP a t c ;; moveAll t a

/-- Let `a ≠ t` be stacks of a store `S` whose stacks have length at most `B`, `a` holding `n` marks
`true` and `t` being empty, and let `c * n ≤ B`. The program `mulP a t c` leaves `c * n` marks on
`a` and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_mulP {a t : K} (hat : a ≠ t) (c : ℕ) {S : Store K σ x} (hS : S.Fits B) {n : ℕ}
    (ha : S.stk a = List.replicate n true) (ht : S.stk t = []) (h : c * n ≤ B) :
    Exec x B (mulP a t c) S (S.set a (List.replicate (c * n) true)) := by
  have h1 := exec_addMulP hat c hS (m := 0) ha ht (by omega)
  have h2 := exec_moveAll hat.symm h1.fits.2 (by simp [hat.symm]; omega)
  refine .seq h1 (h2.congr rfl ?_)
  refine Store.ext rfl (funext fun k => ?_) rfl rfl
  by_cases hkt : k = t
  · subst hkt; simp [hat.symm, ht]
  · by_cases hka : k = a
    · subst hka; simp [hkt, hat.symm]
    · simp [hkt, hka]

/-! ### Binary counters -/

/-- **Successor on binary words.** The operation on binary words, least significant bit first, that
takes the binary form of `n` to that of `n + 1` (`incBits_encodeNat`): every `true` in front of the
first `false` becomes `false`, and that first `false` becomes `true`; if there is no `false`, a last
letter `true` is added. -/
def incBits : List Bool → List Bool
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: incBits l

private lemma natOf_incBits (l : List Bool) : natOf (incBits l) = natOf l + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [incBits]; omega
    · simp [incBits, ih]; omega

private lemma Canon.incBits {l : List Bool} (h : Canon l) : Canon (incBits l) := by
  induction l with
  | nil => simp [Canon, StackProgram.incBits]
  | cons b l ih =>
    rw [canon_cons_iff] at h
    cases b
    · exact canon_cons_iff.mpr ⟨h.1, fun _ => rfl⟩
    · refine canon_cons_iff.mpr ⟨ih h.1, fun h0 => ?_⟩
      have := natOf_incBits l
      rw [h0] at this
      simp at this

/-- The operation `incBits` on binary words takes the binary form of `n` to the binary form of
`n + 1`. -/
lemma incBits_encodeNat (n : ℕ) :
    incBits (Computability.encodeNat n) = Computability.encodeNat (n + 1) := by
  refine (canon_encodeNat n).incBits.natOf_inj (canon_encodeNat _) ?_
  rw [natOf_incBits, natOf_encodeNat, natOf_encodeNat]

/-- The program that applies `incBits` to the binary word on the stack `a`, its least significant
bit on top, with the help of a stack `t` that must be empty at the start: the binary form of `n`
becomes that of `n + 1`. -/
def incP (a t : K) : Prog K σ :=
  .loop (fun _ _ s => decide (s a = some true)) (popP a ;; pushP t fun _ _ _ => false) ;;
    popP a ;; pushP a (fun _ _ _ => true) ;; moveAll t a

/-- Let `a ≠ t` be stacks of a store `S` whose stacks have length at most `B`, `t` being empty and
`a` having length less than `B`. The program `incP a t` replaces the contents `l` of `a`, a binary
word with its least significant bit on top, by `incBits l`, which is the binary form of `n + 1` if
`l` is that of `n`, and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_incP {a t : K} (hat : a ≠ t) {S : Store K σ x} (hS : S.Fits B) (ht : S.stk t = [])
    (hB : (S.stk a).length + 1 ≤ B) :
    Exec x B (incP a t) S (S.set a (incBits (S.stk a))) := by
  have hloop : ∀ (l m : List Bool) (S : Store K σ x), S.Fits B → S.stk a = l → S.stk t = m →
      l.length + m.length ≤ B → ∃ rest i, l = List.replicate i true ++ rest ∧
        rest.head? ≠ some true ∧ Exec x B (.loop (fun _ _ s => decide (s a = some true))
          (popP a ;; pushP t fun _ _ _ => false)) S
          ((S.set a rest).set t (List.replicate i false ++ m)) := by
    intro l
    induction l with
    | nil =>
      intro m S hS hl hm _
      refine ⟨[], 0, rfl, by simp, (Exec.loopF hS (by simp [Store.eval, hl])).congr rfl ?_⟩
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hkt : k = t
      · subst hkt; simp [hm]
      · by_cases hka : k = a
        · subst hka; simp [hkt, hl]
        · simp [hka, hkt]
    | cons b l ih =>
      intro m S hS hl hm hB
      simp only [List.length_cons] at hB
      cases b with
      | false =>
        refine ⟨false :: l, 0, rfl, by simp,
          (Exec.loopF hS (by simp [Store.eval, hl])).congr rfl ?_⟩
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hkt : k = t
        · subst hkt; simp [hm]
        · by_cases hka : k = a
          · subst hka; simp [hkt, hl]
          · simp [hka, hkt]
      | true =>
        have h1 := exec_popP (a := a) hS
        have h2 := exec_pushP (a := t) (f := fun _ _ _ => false) h1.fits.2
          (by simp [hat.symm, hm]; omega)
        obtain ⟨rest, i, hl', hr, h3⟩ := ih (false :: m) _ h2.fits.2 (by simp [hat, hl])
          (by simp [hat.symm, hm, Store.eval]) (by simp; omega)
        refine ⟨rest, i + 1, by simp [List.replicate_succ, hl'], hr, ?_⟩
        refine .loopT hS (by simp [Store.eval, hl]) (.seq h1 h2) (h3.congr rfl ?_)
        refine Store.ext rfl (funext fun k => ?_) rfl rfl
        by_cases hkt : k = t
        · subst hkt
          simp [List.replicate_succ', List.append_assoc]
        · by_cases hka : k = a
          · subst hka; simp [hkt]
          · simp [hka, hkt]
  obtain ⟨rest, i, hl, hr, h1⟩ := hloop (S.stk a) [] S hS rfl ht (by simpa using hS a)
  have hlen : (S.stk a).length = i + rest.length := by rw [hl]; simp
  have hinc : ∀ i, incBits (List.replicate i true ++ rest) =
      List.replicate i false ++ true :: rest.tail := by
    intro i
    induction i with
    | zero =>
      cases rest with
      | nil => rfl
      | cons b l =>
        cases b
        · rfl
        · simp at hr
    | succ i ih => simp [List.replicate_succ, incBits, ih]
  have h2 := exec_popP (a := a) h1.fits.2
  have h3 := exec_pushP (a := a) (f := fun _ _ _ => true) h2.fits.2 (by simp [hat]; omega)
  have h4 := exec_moveAll hat.symm h3.fits.2 (by simp [hat, hat.symm]; omega)
  refine .seq h1 (.seq h2 (.seq h3 (h4.congr rfl ?_)))
  refine Store.ext rfl (funext fun k => ?_) rfl rfl
  by_cases hkt : k = t
  · subst hkt; simp [hat.symm, ht]
  · by_cases hka : k = a
    · subst hka
      simp only [Store.set_stk, ↓reduceIte, hkt, hat.symm, Store.eval, List.append_nil,
        List.reverse_replicate]
      rw [hl, hinc]
    · simp [hka, hkt]

/-! ### Output -/

/-- The store `S` with the word `w` appended to its output; the register, the stacks and the input
head are unchanged. -/
def Store.write {σ : Type} {K : Type} {x : List Bool} (S : Store K σ x) (w : List Bool) :
    Store K σ x := { S with out := S.out ++ w }

omit [DecidableEq K] in
@[simp] private lemma Store.write_reg (S : Store K σ x) (w : List Bool) :
    (S.write w).reg = S.reg := rfl

omit [DecidableEq K] in
/-- Writing a word on the output does not change the stacks. -/
@[simp] lemma Store.write_stk (S : Store K σ x) (w : List Bool) : (S.write w).stk = S.stk := rfl

omit [DecidableEq K] in
@[simp] private lemma Store.write_pos (S : Store K σ x) (w : List Bool) :
    (S.write w).pos = S.pos := rfl

omit [DecidableEq K] in
/-- After the word `w` has been written, the output is the old output followed by `w`. -/
@[simp] lemma Store.write_out (S : Store K σ x) (w : List Bool) :
    (S.write w).out = S.out ++ w := rfl

omit [DecidableEq K] in
/-- Writing the word `w` and then the word `w'` gives the same store as writing `w ++ w'`. -/
lemma Store.write_write (S : Store K σ x) (w w' : List Bool) :
    (S.write w).write w' = S.write (w ++ w') :=
  Store.ext rfl rfl rfl (List.append_assoc _ _ _)

omit [DecidableEq K] in
/-- Writing the empty word does not change the store. -/
@[simp] lemma Store.write_nil (S : Store K σ x) : S.write [] = S :=
  Store.ext rfl rfl rfl (List.append_nil _)

omit [DecidableEq K] in
private lemma Store.Fits.write {S : Store K σ x} (h : S.Fits B) (w : List Bool) :
    (S.write w).Fits B := h

/-- The program that writes on the output the bit that `f` computes from the register, the input
symbol and the stack tops, in one atomic action. -/
def emitP (f : σ → Option Bool → (K → Option Bool) → Bool) : Prog K σ :=
  .act fun r i t => ⟨r, fun _ => .keep, 0, some (f r i t)⟩

omit [DecidableEq K] in
/-- On a store `S` whose stacks have length at most `B`, the program `emitP f` writes on the output
the bit that `f` computes from the register, the input symbol and the stack tops of `S` and changes
nothing else, every stack staying of length at most `B`. -/
lemma exec_emitP {f : σ → Option Bool → (K → Option Bool) → Bool} {S : Store K σ x}
    (hS : S.Fits B) : Exec x B (emitP f) S (S.write [S.eval f]) :=
  exec_act hS hS (Store.ext rfl rfl (moveInputPos_zero _) rfl)

/-- The program that writes a fixed word on the output, letter by letter. -/
def emitW : List Bool → Prog K σ
  | [] => skip
  | b :: w => emitP (fun _ _ _ => b) ;; emitW w

omit [DecidableEq K] in
/-- On a store `S` whose stacks have length at most `B`, the program `emitW w` writes the word `w`
on the output and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_emitW (w : List Bool) {S : Store K σ x} (hS : S.Fits B) :
    Exec x B (emitW w) S (S.write w) := by
  induction w generalizing S with
  | nil =>
    rw [Store.write_nil]
    exact exec_skip hS
  | cons b w ih =>
    refine .seq (exec_emitP hS) ((ih (hS.write _)).congr rfl ?_)
    rw [Store.write_write]
    rfl

/-- The word made of the letters of `l`, each one after `true`: the self-delimiting block of `l`
without its final `false`. -/
def pairs (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

/-- The word `pairs l`, made of the letters of `l`, each one after `true`, is empty if `l` is. -/
@[simp] lemma pairs_nil : pairs [] = [] := rfl

/-- The word `pairs (b :: l)`, made of the letters of `b :: l`, each one after `true`, consists of
`true`, `b` and the word `pairs l`. -/
@[simp] lemma pairs_cons (b : Bool) (l : List Bool) : pairs (b :: l) = true :: b :: pairs l := rfl

/-- The word `pairs (l ++ l')`, made of the letters of a concatenation, each one after `true`, is
the concatenation of `pairs l` and `pairs l'`. -/
@[simp] lemma pairs_append (l l' : List Bool) : pairs (l ++ l') = pairs l ++ pairs l' := by
  simp [pairs]

/-- The self-delimiting block of a word `l` is the word `pairs l`, made of the letters of `l`, each
one after `true`, followed by `false`. -/
lemma delimit_eq (l : List Bool) : delimit l = pairs l ++ [false] := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [delimit, ih]; rfl

/- Writing the images of the letters of a stack, each one after `true`, while moving the letters to
another stack. -/
private def emitMove (f : Bool → Bool) (a b : K) : Prog K σ :=
  .loop (fun _ _ t => (t a).isSome)
    (emitP (fun _ _ _ => true) ;; emitP (fun _ _ t => f ((t a).getD false)) ;; moveOne a b)

private lemma exec_emitMove (f : Bool → Bool) {a b : K} (hab : a ≠ b) {S : Store K σ x}
    (hS : S.Fits B) (h : (S.stk a).length + (S.stk b).length ≤ B) : Exec x B (emitMove f a b) S
      (((S.set b ((S.stk a).reverse ++ S.stk b)).set a []).write (pairs ((S.stk a).map f))) := by
  obtain ⟨l, hl⟩ : ∃ l, S.stk a = l := ⟨_, rfl⟩
  induction l generalizing S with
  | nil =>
    refine (Exec.loopF hS (by simp [Store.eval, hl])).congr rfl ?_
    refine Store.ext rfl (funext fun k => ?_) rfl (by simp [hl])
    by_cases hka : k = a
    · subst hka; simp [hl]
    · by_cases hkb : k = b
      · subst hkb; simp [hka, hl]
      · simp [hka, hkb]
  | cons c l ih =>
    rw [hl] at h
    simp only [List.length_cons] at h
    have h1 := exec_emitP (f := fun _ _ _ => true) hS
    have h2 := exec_emitP (f := fun _ _ t => f ((t a).getD false)) h1.fits.2
    have h3 := exec_moveOne hab h2.fits.2 (c := c) (l := l) (by simpa using hl) (by simp; omega)
    have h4 := ih h3.fits.2 (by simp [hab.symm]; omega) (by simp)
    refine .loopT hS (by simp [Store.eval, hl]) (.seq h1 (.seq h2 h3)) (h4.congr rfl ?_)
    refine Store.ext rfl (funext fun k => ?_) rfl ?_
    · by_cases hka : k = a
      · subst hka; simp
      · by_cases hkb : k = b
        · subst hkb; simp [hka, hl]
        · simp [hka, hkb]
    · simp [Store.eval, hl]

/-- The program that writes the letters of the stack `a` on the output, from its top, each one after
`true`, and keeps the stack, with the help of a stack `b` that must be empty at the start. -/
@[no_expose] def emitKeep (a b : K) : Prog K σ := emitMove id a b ;; moveAll b a

/-- Let `a ≠ b` be stacks of a store `S` whose stacks have length at most `B`, `b` being empty. The
program `emitKeep a b` writes the letters of `a` on the output, from its top, each one after `true`,
and changes nothing else, every stack staying of length at most `B`. -/
lemma exec_emitKeep {a b : K} (hab : a ≠ b) {S : Store K σ x} (hS : S.Fits B)
    (hb : S.stk b = []) : Exec x B (emitKeep a b) S (S.write (pairs (S.stk a))) := by
  have h1 := exec_emitMove id hab hS (by simpa [hb] using hS a)
  have h2 := exec_moveAll hab.symm h1.fits.2 (by simpa [hb, hab.symm] using hS a)
  refine .seq h1 (h2.congr rfl ?_)
  refine Store.ext rfl (funext fun k => ?_) rfl (by simp)
  by_cases hkb : k = b
  · subst hkb; simp [hb]
  · by_cases hka : k = a
    · subst hka; simp [hkb, hab.symm, hb]
    · simp [hkb, hka]

/-- The program that writes the images under `f` of the letters of the stack `a` on the output, from
its bottom, each one after `true`, and keeps the stack, with the help of a stack `b` that must be
empty at the start. -/
@[no_expose] def emitRev (f : Bool → Bool) (a b : K) : Prog K σ := moveAll a b ;; emitMove f b a

/-- Let `a ≠ b` be stacks of a store `S` whose stacks have length at most `B`, `b` being empty. The
program `emitRev f a b` writes the images under `f` of the letters of `a` on the output, from its
bottom, each one after `true`, and changes nothing else, every stack staying of length at most
`B`. -/
lemma exec_emitRev (f : Bool → Bool) {a b : K} (hab : a ≠ b) {S : Store K σ x} (hS : S.Fits B)
    (hb : S.stk b = []) :
    Exec x B (emitRev f a b) S (S.write (pairs ((S.stk a).reverse.map f))) := by
  have h1 := exec_moveAll hab hS (by simpa [hb] using hS a)
  have h2 := exec_emitMove f hab.symm h1.fits.2 (by simpa [hb, hab.symm] using hS a)
  refine .seq h1 (h2.congr rfl ?_)
  refine Store.ext rfl (funext fun k => ?_) rfl (by simp [hb, hab.symm])
  by_cases hkb : k = b
  · subst hkb; simp [hb]
  · by_cases hka : k = a
    · subst hka; simp [hkb, hab.symm, hb]
    · simp [hkb, hka]

/-- The program that writes the letters of the stack `a` on the output, from its top, and empties
the stack. -/
def emitAll (a : K) : Prog K σ :=
  .loop (fun _ _ t => (t a).isSome) (emitP (fun _ _ t => (t a).getD false) ;; popP a)

/-- On a store `S` whose stacks have length at most `B`, the program `emitAll a` writes the letters
of the stack `a` on the output, from its top, empties `a` and changes nothing else, every stack
staying of length at most `B`. -/
lemma exec_emitAll (a : K) {S : Store K σ x}
    (hS : S.Fits B) : Exec x B (emitAll a) S ((S.set a []).write (S.stk a)) := by
  obtain ⟨l, hl⟩ : ∃ l, S.stk a = l := ⟨_, rfl⟩
  induction l generalizing S with
  | nil =>
    refine (Exec.loopF hS (by simp [Store.eval, hl])).congr rfl ?_
    refine Store.ext rfl (funext fun q => ?_) rfl (by simp [hl])
    by_cases hq : q = a
    · subst hq; simp [hl]
    · simp [hq]
  | cons b l ih =>
    have h1 := exec_emitP (f := fun _ _ t => (t a).getD false) hS
    have h2 := exec_popP (a := a) h1.fits.2
    have h3 := ih h2.fits.2 (by simp [hl])
    refine .loopT hS (by simp [Store.eval, hl]) (.seq h1 h2) (h3.congr rfl ?_)
    refine Store.ext rfl (funext fun q => ?_) rfl (by simp [hl, Store.eval])
    by_cases hq : q = a
    · subst hq; simp
    · simp [hq]

/-- The program that removes the top of the stack `a` as long as it is the letter `b`. -/
def popWhile (a : K) (b : Bool) : Prog K σ := .loop (fun _ _ t => decide (t a = some b)) (popP a)

/-- On a store `S` whose stacks have length at most `B`, the program `popWhile a b` removes the
letters `b` on top of the stack `a`, down to the first other letter or to the bottom, and changes
nothing else, every stack staying of length at most `B`. -/
lemma exec_popWhile (a : K) (b : Bool) {S : Store K σ x} (hS : S.Fits B) :
    Exec x B (popWhile a b) S (S.set a ((S.stk a).dropWhile (· == b))) := by
  obtain ⟨l, hl⟩ : ∃ l, S.stk a = l := ⟨_, rfl⟩
  induction l generalizing S with
  | nil =>
    refine (Exec.loopF hS (by simp [Store.eval, hl])).congr rfl ?_
    refine Store.ext rfl (funext fun k => ?_) rfl rfl
    by_cases hka : k = a
    · subst hka; simp [hl]
    · simp [hka]
  | cons c l ih =>
    by_cases hc : c = b
    · subst hc
      have h1 := exec_popP (a := a) hS
      have h2 := ih h1.fits.2 (by simp [hl])
      refine .loopT hS (by simp [Store.eval, hl]) h1 (h2.congr rfl ?_)
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hka : k = a
      · subst hka; simp [hl]
      · simp [hka]
    · refine (Exec.loopF hS (by simp [Store.eval, hl, hc])).congr rfl ?_
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hka : k = a
      · subst hka; simp [hl, hc]
      · simp [hka]

/-! ### Reading the input -/

/-- The position of the input head on the letter of the input word `x` with index `i`, counted from
`0`: it is `i + 1`, or the right boundary position `|x| + 1` if `x` has no such letter. -/
def posAt (x : List Bool) (i : ℕ) : Fin (x.length + 2) := ⟨min i x.length + 1, by omega⟩

/-- At the position `posAt x i` of the input head the input symbol is the letter of `x` with index
`i`, counted from `0`, and blank if there is none. -/
lemma inputAt_posAt (i : ℕ) : inputAt x (posAt x i) = x[i]? := by
  rw [inputAt_eq (i := min i x.length) rfl]
  rcases Nat.le_total i x.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, List.getElem?_eq_none le_rfl, List.getElem?_eq_none h]

/-- A move to the right takes the input head from the position `posAt x i` of the letter with index
`i` to the position `posAt x (i + 1)`. If `x` has no letter with index `i`, both are the right
boundary position `|x| + 1`. -/
lemma move_posAt (i : ℕ) : moveInputPos (posAt x i) 1 = posAt x (i + 1) := by
  have h1 : (posAt x i).val = min i x.length + 1 := rfl
  have h2 : (posAt x (i + 1)).val = min (i + 1) x.length + 1 := rfl
  refine Fin.ext ?_
  rw [val_move_pos, h2]
  split_ifs <;> omega

/-- The program that pushes the letter under the input head on the stack `a`, or `false` at a
boundary position, and moves the input head one step to the right. -/
def readP (a : K) : Prog K σ := pushP a (fun _ i _ => i.getD false) ;; moveP 1

private lemma exec_readP {a : K} {S : Store K σ x} (hS : S.Fits B) (h : (S.stk a).length + 1 ≤ B)
    {i : ℕ} (hi : S.pos = posAt x i) :
    Exec x B (readP a) S ((S.set a (x.getD i false :: S.stk a)).setPos (posAt x (i + 1))) := by
  have h1 := exec_pushP (a := a) (f := fun _ i _ => i.getD false) hS h
  have h2 := exec_moveP (d := 1) h1.fits.2
  refine .seq h1 (h2.congr rfl ?_)
  rw [Store.set_pos, hi, move_posAt, Store.eval, hi, inputAt_posAt]
  rfl

/-- The word of the `m` letters of `J` with the indices `a, a + 1, …, a + m - 1`, counted from `0`,
where letters beyond the end of `J` read as `false`. -/
def field (J : List Bool) (a m : ℕ) : List Bool := List.ofFn fun i : Fin m => J.getD (a + i) false

/-- The field `field J a m` of `m` letters of the word `J` has length `m`. -/
@[simp] lemma length_field (J : List Bool) (a m : ℕ) : (field J a m).length = m := by simp [field]

/-- A field of `0` letters of a word is empty. -/
lemma field_zero (J : List Bool) (a : ℕ) : field J a 0 = [] := by simp [field]

private lemma field_succ (J : List Bool) (a m : ℕ) :
    field J a (m + 1) = field J a m ++ [J.getD (a + m) false] := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rcases Nat.lt_or_ge i m with hi | hi
  · rw [List.getElem_append_left (by simpa using hi)]
    simp only [field, List.getElem_ofFn]
  · obtain rfl : i = m := by simp at h1; omega
    rw [List.getElem_append_right (by simp)]
    simp only [field, List.getElem_ofFn, List.getElem_singleton]

/-- The field of `m + m'` letters of a word from index `a` on is the field of `m` letters from index
`a` on followed by the field of `m'` letters from index `a + m` on. -/
lemma field_add (J : List Bool) (a m m' : ℕ) :
    field J a (m + m') = field J a m ++ field J (a + m) m' := by
  induction m' with
  | zero => simp [field_zero]
  | succ m' ih => rw [← Nat.add_assoc, field_succ, ih, field_succ, Nat.add_assoc, List.append_assoc]

/-- The program that reads as many letters of the input as there are marks on the stack `a` and
pushes them one after the other on the stack `c`, positions beyond the end of the input reading as
`false`. The marks are kept, with the help of a stack `b` that must be empty at the start. -/
def readMany (a b c : K) : Prog K σ := forEach a b (readP c)

/-- Let `a`, `b` and `c` be three distinct stacks of a store `S` on the input word `x` whose stacks
have length at most `B`, `a` holding `n` marks `true`, `b` being empty and the length of `c` plus
`n` being at most `B`, and let the input head be on the letter of `x` with index `i`, or right of
the word if there is none. The program `readMany a b c` puts the reversal of the word of `n` letters
of `x` from index `i` on, read as `false` beyond the end, on top of `c`, moves the input head to the
letter with index `i + n`, or right of the word if there is none, and changes nothing else, every
stack staying of length at most `B`. -/
lemma exec_readMany {a b c : K} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) {S : Store K σ x}
    (hS : S.Fits B) {n i : ℕ} (ha : S.stk a = List.replicate n true) (hb : S.stk b = [])
    (hc : (S.stk c).length + n ≤ B) (hi : S.pos = posAt x i) :
    Exec x B (readMany a b c) S
      ((S.set c ((field x i n).reverse ++ S.stk c)).setPos (posAt x (i + n))) := by
  have hn : n ≤ B := by have := hS a; rwa [ha, List.length_replicate] at this
  have key := exec_forEach (x := x) (B := B) (p := (readP c : Prog K σ)) hab
    (fun m => (S.set c ((field x i m).reverse ++ S.stk c)).setPos (posAt x (i + m))) n
    (fun m => by simp [hca.symm, ha]) (fun m => by simp [hcb.symm, hb])
    (by
      intro k
      simp only [field_zero, List.reverse_nil, List.nil_append, Store.setPos_stk, Store.set_stk]
      split_ifs with h
      · subst h; exact hS k
      · exact hS k)
    (fun m hm R R' _ _ hF => by
      have h := exec_readP (a := c) hF (by simp [hca, hcb]; omega) (i := i + m) (by simp)
      refine h.congr rfl ?_
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hkc : k = c
      · subst hkc
        simp [hca, hcb, field_succ]
      · by_cases hkb : k = b
        · subst hkb; simp [hkc]
        · by_cases hka : k = a
          · subst hka; simp [hkc, hkb]
          · simp [hkc, hkb, hka])
  refine key.congr ?_ rfl
  refine Store.ext rfl (funext fun k => ?_) ?_ rfl
  · by_cases hkc : k = c
    · subst hkc; simp [field_zero]
    · simp [hkc]
  · simpa using hi

/-- Let `S` be a store on the input word `x` whose stacks have length at most `B`, the length of the
stack `c` plus `n` being at most `B`, and let the input head be on the letter of `x` with index `i`,
or right of the word if there is none. Then `n` runs of the program `readP c` put the reversal of
the word of `n` letters of `x` from index `i` on, read as `false` beyond the end, on top of `c`,
move the input head to the letter with index `i + n`, or right of the word if there is none, and
change nothing else, every stack staying of length at most `B`. -/
lemma exec_readConst (n : ℕ) {c : K} {S : Store K σ x} (hS : S.Fits B) {i : ℕ}
    (hc : (S.stk c).length + n ≤ B) (hi : S.pos = posAt x i) :
    Exec x B (rangeP (fun _ => readP c) n) S
      ((S.set c ((field x i n).reverse ++ S.stk c)).setPos (posAt x (i + n))) := by
  have key := exec_rangeP (x := x) (B := B) (p := fun _ => (readP c : Prog K σ))
    (fun m => (S.set c ((field x i m).reverse ++ S.stk c)).setPos (posAt x (i + m))) n
    (by
      intro k
      simp only [field_zero, List.reverse_nil, List.nil_append, Store.setPos_stk, Store.set_stk]
      split_ifs with h
      · subst h; exact hS k
      · exact hS k)
    (fun m hm => by
      have hF : ((S.set c ((field x i m).reverse ++ S.stk c)).setPos (posAt x (i + m))).Fits B := by
        intro k
        simp only [Store.setPos_stk, Store.set_stk]
        split_ifs with h
        · simp; omega
        · exact hS k
      have h := exec_readP (a := c) hF (by simp; omega) (i := i + m) (by simp)
      refine h.congr rfl ?_
      refine Store.ext rfl (funext fun k => ?_) rfl rfl
      by_cases hkc : k = c
      · subst hkc
        simp [field_succ]
      · simp [hkc])
  refine key.congr ?_ rfl
  refine Store.ext rfl (funext fun k => ?_) ?_ rfl
  · by_cases hkc : k = c
    · subst hkc; simp [field_zero]
    · simp [hkc]
  · simpa using hi

/-- The program that reads the input from the input head to its end and pushes the letters one after
the other on the stack `a`. -/
def readRest (a : K) : Prog K σ := .loop (fun _ i _ => i.isSome) (readP a)

/-- Let `S` be a store on the input word `x` whose stacks have length at most `B`, the length of the
stack `a` plus the number of letters of `x` from index `i` on being at most `B`, and let the input
head be on the letter of `x` with index `i`, or right of the word if there is none. The program
`readRest a` puts on top of `a` the reversal of the word of the letters of `x` from index `i` on,
moves the input head right of the word and changes nothing else, every stack staying of length at
most `B`. -/
lemma exec_readRest {a : K} {S : Store K σ x} (hS : S.Fits B) {i : ℕ} (hi : S.pos = posAt x i)
    (h : (S.stk a).length + (x.length - i) ≤ B) :
    Exec x B (readRest a) S ((S.set a ((x.drop i).reverse ++ S.stk a)).setPos
      (posAt x (max i x.length))) := by
  obtain ⟨m, hm⟩ : ∃ m, x.length - i = m := ⟨_, rfl⟩
  induction m generalizing S i with
  | zero =>
    refine (Exec.loopF hS ?_).congr rfl ?_
    · rw [Store.eval, hi, inputAt_posAt, List.getElem?_eq_none (by omega)]
      rfl
    · refine Store.ext rfl (funext fun k => ?_) ?_ rfl
      · by_cases hka : k = a
        · subst hka; simp [List.drop_eq_nil_iff.mpr (by omega : x.length ≤ i)]
        · simp [hka]
      · rw [Store.setPos_pos, max_eq_left (by omega), hi]
  | succ m ih =>
    have h1 := exec_readP (a := a) hS (by omega) hi
    have h2 := ih h1.fits.2 (i := i + 1) (by simp) (by simp; omega) (by omega)
    have hlt : i < x.length := by omega
    refine .loopT hS ?_ h1 (h2.congr rfl ?_)
    · rw [Store.eval, hi, inputAt_posAt, List.getElem?_eq_getElem hlt]
      rfl
    · refine Store.ext rfl (funext fun k => ?_) ?_ rfl
      · by_cases hka : k = a
        · subst hka
          have hd : (x.drop i).reverse = (x.drop (i + 1)).reverse ++ [x[i]] := by
            rw [List.drop_eq_getElem_cons hlt, List.reverse_cons]
          simp [hd, List.getD, List.getElem?_eq_getElem hlt]
        · simp [hka]
      · simp only [Store.setPos_pos]
        congr 1
        omega

/-! ### Loops counted by the input -/

/-- **Grids of ones.** The input word `x` has a grid of `n` letters with step `step`: the product
`step * n` is at most the length of `x`, the letters of `x` with the indices
`0, step, …, step * (n - 1)`, counted from `0`, are `true`, and the letter with index `step * n`, if
there is one, is not. -/
structure Grid (x : List Bool) (n step : ℕ) : Prop where
  /-- The product `step * n` is at most the length of the word. -/
  le : step * n ≤ x.length
  /-- The letters of the grid are `true`. -/
  letter : ∀ i < n, x[step * i]? = some true
  /-- The letter that follows the grid, if there is one, is not `true`. -/
  stop : x[step * n]? ≠ some true

/-- The position of the input head on letter `i` of a grid with step `step` in the word `x`: on the
letter of `x` with index `step * i`, or right of the word if there is none. -/
def Grid.pos {n step : ℕ} (_ : Grid x n step) (i : ℕ) : Fin (x.length + 2) :=
  ⟨min (step * i) x.length + 1, by omega⟩

/-- The word `1^n`, made of `n` letters `true`, has a grid of `n` letters with step `1`. -/
lemma grid_ones (n : ℕ) : Grid (List.replicate n true) n 1 where
  le := by simp
  letter i hi := by simp [hi]
  stop := by simp

/-- For a grid of `n` letters with step `step` in the word `x` and `i ≤ n`, the index `step * i` is
at most the length of `x`. -/
lemma Grid.mul_le {n step : ℕ} (h : Grid x n step) {i : ℕ} (hi : i ≤ n) : step * i ≤ x.length :=
  (Nat.mul_le_mul_left _ hi).trans h.le

/-- Let the word `x` have a grid of `n` letters with step `step`, and let `i ≤ n`. With the input
head on letter `i` of the grid the input symbol is the letter of `x` with index `step * i`, and
blank if there is none. -/
lemma Grid.inputAt_pos {n step : ℕ} (h : Grid x n step) {i : ℕ} (hi : i ≤ n) :
    inputAt x (h.pos i) = x[step * i]? :=
  inputAt_eq (by simp [Grid.pos, h.mul_le hi])

/-- The position of the input head on letter `0` of a grid is position `1`. -/
lemma Grid.pos_zero {n step : ℕ} (h : Grid x n step) : h.pos 0 = 1 :=
  Fin.ext (by simp [Grid.pos])

omit [DecidableEq K] in
/-- On a store `S` whose stacks have length at most `B`, `m` runs of the program `moveP d` move the
input head `m` times in the direction `d`, except that it stays where it is on an attempt to leave
the positions `0, …, |x| + 1` on the input word `x`, and change nothing else, every stack staying of
length at most `B`. -/
lemma exec_moves {d : SignType} (m : ℕ) {S : Store K σ x} (hS : S.Fits B) :
    Exec x B (rangeP (fun _ => moveP d) m) S
      (S.setPos ((fun p => moveInputPos p d)^[m] S.pos)) := by
  have h := exec_rangeP (B := B) (p := fun _ => (moveP d : Prog K σ))
    (fun i => S.setPos ((fun p => moveInputPos p d)^[i] S.pos)) m hS (fun i _ => by
      refine (exec_moveP (S := S.setPos ((fun p => moveInputPos p d)^[i] S.pos)) hS).congr rfl ?_
      rw [Function.iterate_succ_apply']
      rfl)
  exact h.congr rfl rfl

/-- On an input word `x`, `m` moves to the right take the input head from position `p` to position
`p + m`, if `p + m ≤ |x| + 1`. -/
lemma iterate_move_pos (p : Fin (x.length + 2)) (m : ℕ) (h : p.val + m ≤ x.length + 1) :
    ((fun p => moveInputPos p 1)^[m] p).val = p.val + m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', val_move_pos, ih (by omega), ite_eq_right (by omega)]
    ring

/-- On an input word, `m` moves to the left take the input head from position `p` to position
`p - m`, and to position `0` if `p < m`. -/
lemma iterate_move_neg (p : Fin (x.length + 2)) (m : ℕ) :
    ((fun p => moveInputPos p (-1))^[m] p).val = p.val - m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', val_move_neg, ih]
    omega

/-- The program that runs `p` once for every letter of a grid of the input with step `step`: as long
as the input head is on a letter `true`, it runs `p` and moves the input head `step` times to the
right. At the end it moves the input head to position `1`. -/
def forInput (step : ℕ) (p : Prog K σ) : Prog K σ :=
  .loop (fun _ i _ => decide (i = some true)) (p ;; rangeP (fun _ => moveP 1) step) ;; rewindP

omit [DecidableEq K] in
/-- **Loop over a grid of the input.** Let the input word have a grid of `n` letters with step
`step`, and let `g 0, …, g n` be stores, the stacks of `g 0` having length at most `B`. Suppose that
for every `i < n` for which the stacks of `g i` have length at most `B` the program `p` takes `g i`
to `g (i + 1)` when the input head is on letter `i` of the grid in both stores. Then
`forInput step p`, which runs `p` once for every letter of the grid, takes `g 0` to `g n` when the
input head is at position `1` in both stores. All these executions keep every stack of length at
most `B`. -/
lemma exec_forInput {n step : ℕ} (hx : Grid x n step) {p : Prog K σ} (g : ℕ → Store K σ x)
    (h0 : (g 0).Fits B) (h : ∀ i < n, (g i).Fits B →
      Exec x B p ((g i).setPos (hx.pos i)) ((g (i + 1)).setPos (hx.pos i))) :
    Exec x B (forInput step p) ((g 0).setPos 1) ((g n).setPos 1) := by
  have hloop : ∀ m i, i + m = n → (g i).Fits B →
      Exec x B (.loop (fun _ i _ => decide (i = some true)) (p ;; rangeP (fun _ => moveP 1) step))
        ((g i).setPos (hx.pos i)) ((g n).setPos (hx.pos n)) := by
    intro m
    induction m with
    | zero =>
      intro i hi hF
      obtain rfl : i = n := by omega
      refine .loopF hF ?_
      simp only [Store.eval, Store.setPos_pos, hx.inputAt_pos le_rfl]
      simpa using hx.stop
    | succ m ih =>
      intro i hi hF
      have h1 := h i (by omega) hF
      have h2 := exec_moves (d := 1) step h1.fits.2
      have h3 : (fun p => moveInputPos p 1)^[step] (hx.pos i) = hx.pos (i + 1) := by
        have h4 := hx.mul_le (by omega : i + 1 ≤ n)
        have h5 : step * (i + 1) = step * i + step := Nat.mul_succ _ _
        refine Fin.ext ?_
        rw [iterate_move_pos _ _ (by simp only [Grid.pos]; omega)]
        simp only [Grid.pos]
        omega
      refine .loopT hF ?_ (.seq h1 (h2.congr rfl ?_)) (ih (i + 1) (by omega) h2.fits.2)
      · simp only [Store.eval, Store.setPos_pos, hx.inputAt_pos (by omega : i ≤ n)]
        simpa using hx.letter i (by omega)
      · rw [Store.setPos_pos, h3]
        rfl
  have h1 := hloop n 0 (by omega) h0
  rw [hx.pos_zero] at h1
  exact .seq h1 ((exec_rewindP h1.fits.2).congr rfl rfl)

end Cslib.Turing.MultiTapeTM.StackProgram
