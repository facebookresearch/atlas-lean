# Hybrid programs

The hybrid programs of dL over variables `V` are
discrete assignments $x := e$, nondeterministic assignments $x := *$ (a
standard extension beyond Def 1, as used in KeYmaera X), tests $?Q$,
differential equations with evolution domains, nondeterministic choice,
sequential composition, and repetition (arXiv:1910.11232, Def 1). This
is raw syntax: the equation list of an ODE program may be empty or name
a variable more than once; dL well-formedness is not enforced.
