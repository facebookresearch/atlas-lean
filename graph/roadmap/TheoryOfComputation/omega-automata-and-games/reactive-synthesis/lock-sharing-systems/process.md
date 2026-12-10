# Processes

A process is an automaton with states `S`, actions `Act`, a set `uses` of
locks it may use, a partial transition function `delta` from state-action pairs to
operation-state pairs, and an initial state `init`. Transitions mention only the process's own
locks.
