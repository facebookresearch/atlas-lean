# Formulas of monadic first-order logic with polyadic counting

De Bruijn syntax over
countably many unary predicate symbols, with equality. `bot` is falsity, `neg` negation and `conj`
conjunction. `pred p i` says that variable `i` has unary property `p`, and `equal i j` that
variables `i` and `j` are equal. `ex φ` binds index 0 of `φ`, and outer index `j` becomes `j + 1`.
`ge k φ m ψ` says that at least as many `k`-tuples satisfy `φ` as `m`-tuples satisfy `ψ`: in `φ`
the indices below `k` are the tuple's coordinates and index `k + j` is outer index `j`; likewise
with `m` in `ψ`.
