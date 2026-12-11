# A fresh `start` restarts

A `start` arriving inside an unfinished frame discards it
and opens a new candidate: the whole stream is accepted exactly when the new candidate
`start :: rest` is accepted on its own, and the output is what was emitted before the
restart (the prefix's output, then the first `l` bits of the unfinished body) followed by
the new candidate's output.
