# Transition relation

The transition relation of a hybrid program. The
discrete clauses follow Def 2 of arXiv:1910.11232, with the KeYmaera X
nondeterministic assignment extension: assignment updates the state at the
assigned variable; nondeterministic assignment updates it to an arbitrary real;
a test passes only in states satisfying the test formula; loops are the
reflexive-transitive closure. ODE transitions use the supplied relation `ev`
applied to the system and the set of states satisfying the domain formula.
