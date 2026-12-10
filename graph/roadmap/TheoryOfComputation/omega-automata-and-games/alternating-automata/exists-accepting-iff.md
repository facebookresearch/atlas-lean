# Exists accepting iff

A state has an accepting run on `w` exactly when it lies in `A.backward w`. A run with
accepting children can only choose states good for the remaining word; conversely, choosing all
good states gives finitely many children, each with its own accepting run.
