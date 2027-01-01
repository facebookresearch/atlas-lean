# Applied domains

`Domains/<Subject>/` holds proved models whose definitions or hypotheses belong
to one field. Choose the subject of the result, not the field that first needed
it:

- a life table goes in `Domains/Biology`, which has
  [its own conventions](Biology/README.md);
- a finite Markov-chain convergence theorem goes in `MathlibExt`;
- a bioinformatics algorithm goes in `CSLibExt`;
- a physical model goes in `PhyslibExt` if it extends Physlib, and in
  `Domains/Physics` if it stands alone.

Add a subject folder here, not a Lake library for each field. If two libraries
need the same generic result, put it in the foundation library it belongs to and
keep only the domain-specific corollary here.

Modules that moved here from `MathlibExt` keep their namespaces, such as
`MathlibExt.Probability.Finance.BinomialNoArbitrage`: don't rename them to match
the folder. The finite-state asset-pricing theorem stays in
[`MathlibExt/Probability/Finance`](../MathlibExt/Probability/Finance/): don't copy
it here.

Tests go in [`DomainsTest`](../tests/DomainsTest/README.md), and results awaiting
a proof in [`WantedExt`](../WantedExt/README.md).
[Library roles](../../docs/contributing/code-style.md#library-roles) says what
each library may import.
