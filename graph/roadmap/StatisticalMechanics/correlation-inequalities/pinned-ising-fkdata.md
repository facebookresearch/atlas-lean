# Pinned Ising FKData

A record of five quantities, which this structure leaves unconstrained: a weight `gibbsWeight`
on spin configurations of `V`; a value `conditional` for each partial spin prescription
`V → Option Bool` and each set of spin configurations; a weight `fkWeight` on configurations of
the retained labels `RetainedLabel edge F`; a value `fkProbability` for each set of such
configurations; and a real number `terminalProbability`.
