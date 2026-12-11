# The veto-to-MULTIPLE-KNAPSACK map on bit strings

A total function on all bit strings.
When `instanceValid x` holds it outputs an encoding of the MULTIPLE KNAPSACK instance built from
the decoded tuple (`vetoMKMap_of_valid`); on every other `x` it outputs the canonical bytes
`bitEncode ([], [], 1)` of a fixed no-instance (`vetoMKMap_of_not_valid`).
