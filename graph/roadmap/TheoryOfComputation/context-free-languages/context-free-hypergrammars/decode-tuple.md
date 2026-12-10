# Decode Tuple

Decode an encoded tuple letter to an assignment of the `k` variables:
variable `j` gets the letter `a` when entry `j` is `(true, a)`, and padding
when that entry is `(false, _)` or missing. Entries at index `k` or more are
ignored.
