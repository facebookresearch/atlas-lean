# A BSS machine evaluates an input to an output

`Evaluates M O x y` holds when finitely many
steps of `M` with oracle `O` lead from `initial x` to a state whose instruction is `halt`, whose
index register `1` is nonnegative, and whose first `s.index 1` real registers form `y`.
