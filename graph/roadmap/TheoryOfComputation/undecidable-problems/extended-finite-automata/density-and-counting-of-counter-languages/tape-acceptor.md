# Tape Acceptor

A nondeterministic machine with one one-way read-only input tape, whose head never moves
left, and one two-way worktape. The unused output tape of CSLib's model emits nothing;
accepting states have no successors. The worktape alphabet is `Option Γ`, with `none` the
blank symbol.
