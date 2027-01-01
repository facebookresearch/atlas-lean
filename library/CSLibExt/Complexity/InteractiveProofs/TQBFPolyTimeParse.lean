/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.InteractiveProofs.TQBFPolyTimeSizes

/-!
# Reading challenges and replies in polynomial time

The verifier of Shamir's protocol reads numbers of `p` bits from the coins and from the prover's
replies and reduces them mod `p`. For a `UPoly` modulus $p > 0$ and a `UPoly` count $k$, the list
`challenges p k w` of the first $k$ blocks of $p$ bits of $w$, read in binary and reduced mod $p$,
is computable in unary in polynomial time (`isPolyTime_challenges`), and so is, for each round
$i < L$, the list of the residues of the reply `t.getD (2 i + 1) []` (`isPolyTime_replyResidues`).
-/

@[expose] public section

namespace Cslib.Complexity.TQBFProtocol

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.TM2Recursive (bitsVal)

/-- **One step of reading challenges.** From the rest $w$ of the bits and the residues read so
far, read the next block of $p$ bits as a residue mod $p$ in unary and drop it from $w$:
`(w.drop p, acc ++ [List.replicate (bitsVal (w.take p) % p) ()])`. -/
private def chunkStep (p : ℕ) (st : List Bool × List (List Unit)) : List Bool × List (List Unit) :=
  (st.1.drop p, st.2 ++ [List.replicate (bitsVal (st.1.take p) % p) ()])

private theorem chunkStep_foldl_snd (p : ℕ) : ∀ (k : ℕ) (w : List Bool) (acc : List (List Unit)),
    ((List.replicate k ()).foldl (fun st (_ : Unit) => chunkStep p st) (w, acc)).2 =
      acc ++ (challenges p k w).map fun r => List.replicate r ()
  | 0, w, acc => by simp [challenges, readChunks]
  | k + 1, w, acc => by
    rw [List.replicate_succ, List.foldl_cons, show chunkStep p (w, acc) = (w.drop p,
      acc ++ [List.replicate (bitsVal (w.take p) % p) ()]) from rfl, chunkStep_foldl_snd p k]
    simp [challenges, readChunks]

private theorem chunkStep_foldl_fst (p : ℕ) : ∀ (k : ℕ) (w : List Bool) (acc : List (List Unit)),
    ∃ j, ((List.replicate k ()).foldl (fun st (_ : Unit) => chunkStep p st) (w, acc)).1 =
      w.drop j
  | 0, w, acc => ⟨0, by simp⟩
  | k + 1, w, acc => by
    rw [List.replicate_succ, List.foldl_cons]
    obtain ⟨j, hj⟩ := chunkStep_foldl_fst p k (w.drop p) (acc ++ _)
    exact ⟨_, hj.trans List.drop_drop⟩

section challenges

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]

private theorem isPolyTime_chunkStep {p : α → ℕ} (hp : UPoly p) (hpos : ∀ a, 0 < p a) :
    IsPolyTime fun q : α × (List Bool × List (List Unit)) × Unit => chunkStep (p q.1) q.2.1 := by
  have h21 : IsPolyTime fun q : α × (List Bool × List (List Unit)) × Unit => q.2.1 :=
    isPolyTime_prod_snd.comp isPolyTime_prod_fst
  have hw : IsPolyTime fun q : α × (List Bool × List (List Unit)) × Unit => q.2.1.1 :=
    h21.comp isPolyTime_prod_fst
  have hacc : IsPolyTime fun q : α × (List Bool × List (List Unit)) × Unit => q.2.1.2 :=
    h21.comp isPolyTime_prod_snd
  have hp' : UPoly fun q : α × (List Bool × List (List Unit)) × Unit => p q.1 :=
    isPolyTime_prod_fst.comp hp
  have hv : UPoly fun q : α × (List Bool × List (List Unit)) × Unit =>
      bitsVal (q.2.1.1.take (List.replicate (p q.1) ()).length) % p q.1 :=
    upoly_bitsVal_mod (isPolyTime_take hw hp') hp' (fun q => hpos q.1)
  refine isPolyTime_congr (isPolyTime_fun_pair (isPolyTime_drop hw hp')
    ((isPolyTime_fun_pair hacc hv).comp isPolyTime_list_concat)) (fun q => ?_)
  simp [chunkStep]

/-- **Reading challenges is polynomial-time.** For a `UPoly` modulus $p > 0$, a `UPoly` count
$k$ and polynomial-time bits $w$, the residues `challenges p k w`, in unary. -/
theorem isPolyTime_challenges {p k : α → ℕ} {w : α → List Bool} (hp : UPoly p)
    (hpos : ∀ a, 0 < p a) (hk : UPoly k) (hw : IsPolyTime w) :
    IsPolyTime fun a => (challenges (p a) (k a) (w a)).map fun r => List.replicate r () := by
  obtain ⟨qp, hqp⟩ := hp.length_bound
  obtain ⟨qk, hqk⟩ := hk.length_bound
  obtain ⟨qw, hqw⟩ := PolyDecode.length_bound hw
  refine isPolyTime_congr ((isPolyTime_foldl
    (init := fun a => ((w a, []) : List Bool × List (List Unit)))
    (step := fun a st (_ : Unit) => chunkStep (p a) st) hk
    (isPolyTime_fun_pair hw (isPolyTime_fun_const [])) (isPolyTime_chunkStep hp hpos)
    (Polynomial.C 2 * qw + qk * (Polynomial.C 2 * qp + Polynomial.C 1) + Polynomial.C 1)
    (fun a j => ?_)).comp isPolyTime_prod_snd) (fun a => ?_)
  · rw [List.take_replicate]
    obtain ⟨i, hi⟩ := chunkStep_foldl_fst (p a) (min j (k a)) (w a) []
    have h1 := (length_encode_drop_le (w a) i).trans (hqw a)
    have h2 : (bitEncode ((List.replicate (min j (k a)) ()).foldl
        (fun st (_ : Unit) => chunkStep (p a) st) (w a, [])).2).length ≤
        qk.eval (bitEncode a).length * (2 * qp.eval (bitEncode a).length + 1) := by
      rw [chunkStep_foldl_snd, List.nil_append]
      refine (length_encode_list_le _ (p a) ?_).trans ?_
      · intro y hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
        rw [length_encode_unit_list, List.length_replicate]
        simp only [challenges, List.mem_map] at hr
        obtain ⟨c, -, rfl⟩ := hr
        exact (Nat.mod_lt _ (hpos a)).le
      · simp only [List.length_map, length_readChunks, challenges]
        exact Nat.mul_le_mul ((Nat.min_le_right _ _).trans (hqk a)) (by have := hqp a; omega)
    rw [show ((List.replicate (min j (k a)) ()).foldl (fun st (_ : Unit) => chunkStep (p a) st)
        (w a, [])) = (((List.replicate (min j (k a)) ()).foldl
          (fun st (_ : Unit) => chunkStep (p a) st) (w a, [])).1,
        ((List.replicate (min j (k a)) ()).foldl
          (fun st (_ : Unit) => chunkStep (p a) st) (w a, [])).2) from rfl, encode_prod,
      List.length_append, length_delimit, hi]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    omega
  · simp only [Function.comp_apply]
    rw [chunkStep_foldl_snd, List.nil_append]

/-- **Reading the prover's replies is polynomial-time.** If $p > 0$, $d$ and $L$ are `UPoly`
and the transcript $t$ is polynomial-time, then the map sending $a$ to the list, over the rounds
$i < L$, of the residues mod $p$ of the $d + 1$ numbers of $p$ bits in the reply
`t.getD (2 i + 1) []`, each residue in unary, is polynomial-time. -/
theorem isPolyTime_replyResidues {p d L : α → ℕ} {t : α → List (List Bool)} (hp : UPoly p)
    (hpos : ∀ a, 0 < p a) (hd : UPoly d) (hL : UPoly L) (ht : IsPolyTime t) :
    IsPolyTime fun a => ((List.range (L a)).map fun i => (t a).getD (2 * i + 1) []).map
      fun w => (challenges (p a) (d a + 1) w).map fun r => List.replicate r () := by
  have hu : UPoly fun q : α × List Unit => q.2.length := upoly_of_unit isPolyTime_prod_snd
  have hidx : UPoly fun q : α × List Unit => 2 * q.2.length + 1 :=
    ((hu.add hu).add (upoly_const 1)).congr (fun q => by ring)
  have hw : IsPolyTime fun a => ((List.range (L a)).map fun i => List.replicate i ()).map
      fun u => (t a).getD (List.replicate (2 * u.length + 1) ()).length [] :=
    isPolyTime_map (isPolyTime_urange hL)
      (isPolyTime_getD (isPolyTime_prod_fst.comp ht) hidx (isPolyTime_fun_const []))
  have hres := isPolyTime_map (g := fun a w => (challenges (p a) (d a + 1) w).map
      fun r => List.replicate r ()) hw
    (isPolyTime_challenges (isPolyTime_prod_fst.comp hp) (fun q => hpos q.1)
      ((UPoly.comp isPolyTime_prod_fst hd).add (upoly_const 1)) isPolyTime_prod_snd)
  exact isPolyTime_congr hres (fun a => by simp [List.map_map, Function.comp_def])

end challenges

end Cslib.Complexity.TQBFProtocol
