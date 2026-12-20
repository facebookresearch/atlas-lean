/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.TQBFProtocol
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Arithmetic

/-!
# The parameters of Shamir's protocol for TQBF in unary polynomial time

For a decoded instance `(Q, φ)`, the number of rounds $L = |\mathrm{shamirOps}\ Q|$, the degree
bound $d = \max(2, \mathrm{numLits}\ \varphi)$ and the prime $p$ = `tqbfPrime Q φ` are computable
in unary in polynomial time (`UPoly`): $L = m (m + 3) / 2$ for $m = |Q|$,
$\mathrm{numLits}\ \varphi$ is at most the length of the encoding of $\varphi$, and the prime is
found among
$K, \dots, 2K$ by trial division in unary. Consequently the unary forms of `tqbfRounds`,
`tqbfCoins` and `tqbfCap` are polynomial-time (`isPolyTime_tqbfRounds`, `isPolyTime_tqbfCoins`,
`isPolyTime_tqbfCap`).
-/

@[expose] public section

namespace Cslib.Complexity.TQBFProtocol

open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.QBFArithmetization
open Cslib.Logic.LegacyPL MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory

/-- **A decoded TQBF instance.** A quantifier prefix and a CNF matrix,
`List (Bool × ℕ) × CNF`. -/
abbrev TQBFInst := List (Bool × ℕ) × CNF

/-! ### The number of literals and the number of rounds -/

theorem numLits_le_encode : ∀ φ : CNF, numLits φ ≤ (bitEncode φ).length
  | [] => by simp [numLits]
  | C :: φ => by
    have h1 := length_le_encode_list C
    have h2 := numLits_le_encode φ
    simp only [numLits, List.map_cons, List.sum_cons] at h2 ⊢
    rw [length_encode_cons]
    omega

theorem foldl_numLits (r : CNF) (n : ℕ) :
    r.foldl (fun acc (C : CNFClause) => acc ++ C.map fun _ => ()) (List.replicate n ()) =
      List.replicate (n + numLits r) () := by
  induction r generalizing n with
  | nil => simp [numLits]
  | cons C r ih =>
    rw [List.foldl_cons, List.map_const', ← List.replicate_add, ih]
    simp only [numLits, List.map_cons, List.sum_cons]
    congr 1
    omega

theorem upoly_numLits : UPoly fun φ : CNF => numLits φ := by
  have hs : IsPolyTime fun q : CNF × List Unit × CNFClause => q.2.1 ++ q.2.2.map fun _ => () :=
    (isPolyTime_fun_pair (isPolyTime_prod_snd.comp isPolyTime_prod_fst)
      ((isPolyTime_prod_snd.comp isPolyTime_prod_snd).comp isPolyTime_unaryLength)).comp
      isPolyTime_list_append
  refine isPolyTime_congr (isPolyTime_foldl (init := fun _ => ([] : List Unit))
    (step := fun _ acc (C : CNFClause) => acc ++ C.map fun _ => ()) isPolyTime_fun_id
    (isPolyTime_fun_const []) hs Polynomial.X (fun φ k => ?_)) (fun φ => ?_)
  · rw [show ([] : List Unit) = List.replicate 0 () from rfl, foldl_numLits,
      length_encode_unit_list, List.length_replicate, Polynomial.eval_X, Nat.zero_add]
    exact (numLits_le_encode _).trans (length_encode_take_le φ k)
  · rw [show ([] : List Unit) = List.replicate 0 () from rfl, foldl_numLits, Nat.zero_add]

theorem length_shamirOps_eq (Q : List (Bool × ℕ)) :
    (shamirOps Q).length = Q.length * (Q.length + 3) / 2 := by
  have h := two_mul_length_shamirOpsFrom Q []
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at h
  change (shamirOpsFrom [] Q).length = _
  generalize Q.length * (Q.length + 3) = X at h ⊢
  omega

theorem upoly_length_shamirOps : UPoly fun Q : List (Bool × ℕ) => (shamirOps Q).length := by
  have hm : UPoly fun Q : List (Bool × ℕ) => Q.length := upoly_length isPolyTime_fun_id
  exact ((hm.mul (hm.add (upoly_const 3))).div (upoly_const 2)).congr
    (fun Q => (length_shamirOps_eq Q).symm)

/-! ### The prime -/

private theorem bne_zero_eq (x : ℕ) : (x != 0) = !decide (x = 0) := by
  rw [Bool.eq_iff_iff]
  simp [bne_iff_ne]

theorem isPrimeTD_eq (n : ℕ) : isPrimeTD n = (decide (2 ≤ n) &&
    ((List.range n).map fun k => List.replicate k ()).all
      fun u => decide (u.length < 2) || !decide (n % u.length = 0)) := by
  unfold isPrimeTD
  rw [List.all_map]
  congr 2
  funext k
  simp only [Function.comp_apply, List.length_replicate, bne_zero_eq]

theorem isPolyTime_isPrimeTD {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
    {n : α → ℕ} (hn : UPoly n) : IsPolyTime fun a => isPrimeTD (n a) := by
  have hu : UPoly fun q : α × List Unit => q.2.length := upoly_of_unit isPolyTime_prod_snd
  have hp : IsPolyTime fun q : α × List Unit =>
      decide (q.2.length < 2) || !decide (n q.1 % q.2.length = 0) :=
    isPolyTime_fun_combine (· || ·) (isPolyTime_ult hu (upoly_const 2))
      (isPolyTime_fun_not (isPolyTime_ueq ((hn.comp isPolyTime_prod_fst).mod hu) (upoly_const 0)))
  exact isPolyTime_congr (isPolyTime_fun_and (isPolyTime_ule (upoly_const 2) hn)
    (isPolyTime_all (isPolyTime_urange hn) hp)) (fun a => (isPrimeTD_eq (n a)).symm)

theorem replicate_choosePrime (K : ℕ) : List.replicate (choosePrime K) () =
    ((((List.range (K + 1)).map fun k => List.replicate k ()).map
      fun u => List.replicate K () ++ u).find? fun u => isPrimeTD u.length).getD
      (List.replicate 2 ()) := by
  have h1 : ((List.range (K + 1)).map fun k => List.replicate k ()).map
      (fun u => List.replicate K () ++ u) =
        (List.range' K (K + 1)).map fun k => List.replicate k () := by
    rw [List.range'_eq_map_range, List.map_map, List.map_map]
    congr 1
    funext k
    exact (List.replicate_add K k ()).symm
  have h2 : ((fun u : List Unit => isPrimeTD u.length) ∘ fun k => List.replicate k ()) =
      isPrimeTD := by
    funext k
    simp
  rw [h1, List.find?_map, h2, Option.getD_map]
  rfl

theorem upoly_choosePrime {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
    {K : α → ℕ} (hK : UPoly K) : UPoly fun a => choosePrime (K a) := by
  have hl : IsPolyTime fun a => ((List.range (K a + 1)).map fun k => List.replicate k ()).map
      fun u => List.replicate (K a) () ++ u :=
    isPolyTime_map (g := fun a u => List.replicate (K a) () ++ u)
      (isPolyTime_urange (hK.add (upoly_const 1)))
      ((isPolyTime_fun_pair (isPolyTime_prod_fst.comp hK) isPolyTime_prod_snd).comp
        isPolyTime_list_append)
  exact isPolyTime_congr (isPolyTime_find_getD hl
    (isPolyTime_isPrimeTD (upoly_of_unit isPolyTime_prod_snd))
    (isPolyTime_fun_const (List.replicate 2 ()))) (fun a => (replicate_choosePrime (K a)).symm)

theorem tqbfPrime_eq (Q : List (Bool × ℕ)) (φ : CNF) :
    tqbfPrime Q φ = choosePrime (6 * (shamirOps Q).length * max 2 (numLits φ) + 6) := by
  unfold tqbfPrime
  rfl

/-- The number of rounds `(shamirOps Q).length` is `UPoly` in the decoded instance. -/
theorem upoly_rounds : UPoly fun i : TQBFInst => (shamirOps i.1).length :=
  isPolyTime_prod_fst.comp upoly_length_shamirOps

/-- The degree bound `max 2 (numLits φ)` is `UPoly` in the decoded instance. -/
theorem upoly_degree : UPoly fun i : TQBFInst => max 2 (numLits i.2) :=
  (upoly_const 2).max (isPolyTime_prod_snd.comp upoly_numLits)

/-- The prime `tqbfPrime Q φ` is `UPoly` in the decoded instance. -/
theorem upoly_tqbfPrime : UPoly fun i : TQBFInst => tqbfPrime i.1 i.2 :=
  (upoly_choosePrime ((((upoly_const 6).mul upoly_rounds).mul upoly_degree).add
    (upoly_const 6))).congr (fun i => (tqbfPrime_eq i.1 i.2).symm)

theorem tqbfPrime_pos (Q : List (Bool × ℕ)) (φ : CNF) : 0 < tqbfPrime Q φ :=
  (tqbfPrime_spec Q φ).1.pos

/-! ### Rounds, coins and the cap -/

/-- A function of the decoded instance, and `0` on inputs that do not decode, is `UPoly` on
inputs when it is `UPoly` on decoded instances. -/
theorem upoly_of_decoded {f : TQBFInst → ℕ} (hf : UPoly f) :
    UPoly fun x : List Bool => if (bitDecode (α := TQBFInst) x).isSome then
      f (decodeD (α := TQBFInst) x) else 0 :=
  UPoly.ite (PolyDecode.isPolyTime_isSome (α := TQBFInst))
    (PolyDecode.isPolyTime_decodeD.comp hf) (upoly_const 0)

theorem isPolyTime_tqbfRounds : IsPolyTime fun x => List.replicate (tqbfRounds x) false :=
  isPolyTime_replicate_false ((upoly_of_decoded upoly_rounds).congr (fun x => by
    unfold tqbfRounds
    rcases h : bitDecode (α := TQBFInst) x with _ | ⟨Q, φ⟩ <;> simp [decodeD, h]))

theorem isPolyTime_tqbfCoins : IsPolyTime fun x => List.replicate (tqbfCoins x) false :=
  isPolyTime_replicate_false ((upoly_of_decoded (upoly_rounds.mul upoly_tqbfPrime)).congr
    (fun x => by
      unfold tqbfCoins
      rcases h : bitDecode (α := TQBFInst) x with _ | ⟨Q, φ⟩ <;> simp [decodeD, h]))

theorem isPolyTime_tqbfCap : IsPolyTime fun x => List.replicate (tqbfCap x) false :=
  isPolyTime_replicate_false ((upoly_of_decoded
    ((upoly_degree.add (upoly_const 1)).mul upoly_tqbfPrime)).congr (fun x => by
      unfold tqbfCap
      rcases h : bitDecode (α := TQBFInst) x with _ | ⟨Q, φ⟩ <;> simp [decodeD, h]))

end Cslib.Complexity.TQBFProtocol
