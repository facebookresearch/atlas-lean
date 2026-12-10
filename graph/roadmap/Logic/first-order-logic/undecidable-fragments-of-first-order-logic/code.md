# Codes of polyadic counting formulas

The code of a formula is `Nat.pair t c`, where
`t = 0, …, 6` is the position of its constructor in `bot`, `pred`, `equal`, `neg`, `conj`, `ex`,
`ge`, and `c` pairs its fields: `0` for `bot`, `Nat.pair p i` for `pred p i`, `Nat.pair i j` for
`equal i j`, `φ.code` for `neg φ` and `ex φ`, `Nat.pair φ.code ψ.code` for `conj φ ψ`, and
`Nat.pair (Nat.pair k φ.code) (Nat.pair m ψ.code)` for `ge k φ m ψ`.
