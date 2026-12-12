# Nominal NFA

An equivariant, orbit-finite nondeterministic automaton with finite initial and successor sets:
a Mathlib `NFA` over types `α` and `Q` equipped with `Equiv.Perm Atom`-actions (without yet
assuming finite supports) whose initial states, accepting states and transitions are invariant,
whose state space has finitely many orbits, and which has finitely many initial states and finitely
many successors of each state on each letter.
