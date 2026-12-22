# A register automaton on annotated letters and their copies

Take the disjoint union of the
component checking for an invalid accepting-run code of `A` and the component simulating an
annotated run of `A` alongside `B`. The initial states are the ready checker with no defined
registers and the ready simulators for the initial states of `B`; the rules are `rulesFrom` over
`allSrc` and `allLabels`. Mark the sink and all copy-pending checker states accepting. A ready
checker accepts when `AccOK` fails; a ready simulator accepts when `AccOK` holds and its `B` state
accepts. No copy-pending simulator accepts.
