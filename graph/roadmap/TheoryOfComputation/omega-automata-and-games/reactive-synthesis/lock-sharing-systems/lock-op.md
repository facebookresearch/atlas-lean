# Lock operations

Lock operations over a lock type `T`: acquiring a lock, releasing a
lock, or doing nothing. For a process using locks `T_p`, only operations mentioning locks in
`T_p` may occur in transitions (see `Process.delta_mem`).
