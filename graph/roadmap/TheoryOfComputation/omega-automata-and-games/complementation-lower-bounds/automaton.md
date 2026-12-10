# Automaton

The witness for Michel's bound. From a numbered state, a run can wait on any letter or
read its own letter to enter the accepting hub. Reading the next letter from the hub stores
that letter's number, or enters the sink if it is the delimiter `none`. Any nonsink state
may be initial.
