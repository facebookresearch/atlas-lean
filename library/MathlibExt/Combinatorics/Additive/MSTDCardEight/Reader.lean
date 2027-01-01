/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.MSTDCardEight.Core
public meta import Lean.Elab.Command
public meta import Mathlib.Data.Nat.Bits

/-!
# Reading certificates for the eight-point classification

Each instruction constructs a term of the indexed certificate type; its two indices record the
required and excluded equalities of pair sums.
-/

namespace MetaMathlibExt.MSTDCardEight
open Lean Elab Command

-- Lowercase base32hex digits carry four payload bits and one continuation bit per digit.
-- A backward copy starts with @, ~ or : for two, three or four little-endian distance
-- digits (distance minus one), followed by one digit for length minus five.
private meta def digit (c : Char) : Except String Nat := do
  let x := c.toNat
  if '0'.toNat ≤ x && x ≤ '9'.toNat then return x - '0'.toNat
  if 'a'.toNat ≤ x && x ≤ 'v'.toNat then return x - 'a'.toNat + 10
  throw "invalid certificate digit"

private meta def unpack (s : String) : Except String (Array Nat) := do
  let src := (s.toList.filter fun c => !c.isWhitespace).toArray
  let mut digits : Array Nat := #[]
  let mut i := 0
  while i < src.size do
    let c := src[i]!
    i := i + 1
    if c == '@' || c == '~' || c == ':' then
      let n := if c == '@' then 2 else if c == '~' then 3 else 4
      if src.size ≤ i + n then throw "truncated certificate copy"
      let mut distance := 1
      for j in [:n] do
        distance := distance + ((← digit src[i + j]!) <<< (5 * j))
      let length := (← digit src[i + n]!) + 5
      if digits.size < distance then throw "invalid certificate copy distance"
      for _ in [:length] do
        let d := digits[digits.size - distance]!
        digits := digits.push d
      i := i + n + 1
    else
      digits := digits.push (← digit c)
  let mut out := #[]
  let mut acc := 0
  let mut shift := 0
  for n in digits do
    acc := acc ||| ((n % 16) <<< shift)
    if n < 16 then out := out.push acc; acc := 0; shift := 0 else shift := shift + 4
  if shift != 0 then throw "unfinished certificate integer"
  return out

private meta structure Row where
  a : Nat
  y : Nat
  n : Nat
  term : Expr

private meta structure Node where
  y : Nat
  n : Nat
  term : Expr

private meta instance instInhabitedRow : Inhabited Row := ⟨⟨0, 0, 0, default⟩⟩

private meta instance instInhabitedNode : Inhabited Node := ⟨⟨0, 0, default⟩⟩

private meta def lit := mkRawNatLit

private meta def refl (n : Nat) : Expr :=
  mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (lit n)

private meta def intLit (z : Int) : Expr := match z with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (lit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (lit n)

private meta def weights (l : List Nat) : Expr :=
  let typ := mkConst ``Weight
  l.foldr (fun n tail =>
    let v k := intLit (Int.ofNat k - 3)
    let w := mkApp3 (mkConst ``Weight.mk) (v (n%7)) (v (n/7%7)) (v (n/49))
    mkApp3 (mkConst ``List.cons [.zero]) typ w tail) (mkApp (mkConst ``List.nil [.zero]) typ)

private meta def rule (i j eq ne : Nat) (l : List Nat) : Row :=
  let a := (1 <<< i) ||| (1 <<< j)
  ⟨a, eq, ne, mkAppN (mkConst ``Rule.mk) #[lit a,lit eq,lit ne,lit i,lit j,weights l,
    refl a,refl eq,refl ne]⟩

private meta def cutTy (v : Node) := mkApp2 (mkConst ``Cut) (lit v.y) (lit v.n)

/-- Declare the roots of a postorder certificate fragment. The first section contains the Farkas
rules used by the fragment; each following instruction refers only to earlier rows. -/
scoped syntax (name := decodeCuts) "decode_cuts " ident+ " from " str : command

@[command_elab decodeCuts] public meta def elabCuts : CommandElab
  | `(decode_cuts $outs:ident* from $text:str) => do
    let .ok nums := unpack text.getString | throwError "invalid certificate encoding"
    let mut pos := 1
    let mut rules := #[]
    for _ in [:nums[0]!] do
      let k := nums[pos]!
      let len := nums[pos+3]!
      let ws := (nums.extract (pos+4) (pos+4+len)).toList
      rules := rules.push (rule (k/126) (k%126) nums[pos+1]! nums[pos+2]! ws)
      pos := pos+4+len
    -- Postorder opcodes: count bound, clash, the two target masks, rule application,
    -- split, and export. Child indices point backwards. Only ordinary constructors and
    -- reflexivity are emitted; `addDecl` checks their dependent indices and every witness.
    let mut nodes : Array Node := #[]
    let mut exported := 0
    while pos < nums.size do
      let op := nums[pos]!
      pos := pos+1
      match op with
      | 0 =>
        let y := nums[pos]!
        let n := nums[pos+1]!
        let checked := mkApp2 (mkConst ``Eq.refl [.succ .zero])
          (mkConst ``Bool) (mkConst ``Bool.true)
        let term := mkApp3 (mkConst ``Cut.count) (lit y) (lit n) checked
        nodes := nodes.push ⟨y,n,term⟩
        pos := pos+2
      | 1 =>
        let k := nums[pos]!
        nodes := nodes.push ⟨1 <<< k, 1 <<< k, mkApp (mkConst ``Cut.clash) (lit k)⟩
        pos := pos+1
      | 2 => nodes := nodes.push ⟨41541227088174058862715849216622594,0,mkConst ``Cut.conway⟩
      | 3 => nodes := nodes.push ⟨23967642462404859295741326975430623232,0,mkConst ``Cut.reflected⟩
      | 4 =>
        let r := rules[nums[pos]!]!
        let v := nodes[nums[pos+1]!]!
        let term := mkAppN (mkConst ``Cut.infer)
          #[lit r.a, lit r.y, lit r.n, lit v.y, lit v.n, r.term, v.term]
        nodes := nodes.push ⟨Nat.ldiff v.y r.y ||| r.a, Nat.ldiff v.n r.n, term⟩
        pos := pos+2
      | 5 =>
        let k := nums[pos]!
        let s := nodes[nums[pos+1]!]!
        let t := nodes[nums[pos+2]!]!
        let term := mkAppN (mkConst ``Cut.split)
          #[lit k,lit s.y,lit s.n,lit t.y,lit t.n,s.term,t.term]
        nodes := nodes.push ⟨Nat.ldiff s.y (1 <<< k) ||| t.y,s.n ||| Nat.ldiff t.n (1 <<< k),term⟩
        pos := pos+3
      | 6 =>
        let some id := outs[exported]? | throwError "extra certificate root"
        let some v := nodes[nums[pos]!]? | throwError "bad root index"
        let declName := (← getCurrNamespace) ++ id.getId
        liftCoreM <| addDecl (.defnDecl {
          name := declName
          levelParams := []
          type := cutTy v
          value := v.term
          safety := .safe
          hints := .opaque })
        exported := exported+1
        pos := pos+1
      | _ => throwError "invalid certificate instruction"
    unless exported == outs.size do throwError "missing certificate root"
  | _ => throwUnsupportedSyntax

end MetaMathlibExt.MSTDCardEight
