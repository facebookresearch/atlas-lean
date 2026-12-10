# Effect of a work-tape operation

The move from `before` to `after` performs the
operation on the state, the work tape and the storage set. `write target word` moves to `target`,
appends `word` to the tape and keeps the storage. `insert target` and `remove target` move to
`target`, add the tape word to the storage or remove it from the storage, and clear the tape.
`test positive negative` moves to `positive` if the tape word is in the storage and to `negative`
otherwise, clears the tape and keeps the storage. The unread input is left to `Reads`.
