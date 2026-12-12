# Experiment protocol

The primary endpoint is elapsed time to decide acceptance of the *same supplied
positive advice* for a batch of eligible source-ID edits, returning the IDs,
cost and verdict in order. This does not measure minimum repair discovery.
Use the two Capture dockets at width one, horizon two, with the public probe and
two follow-ups. Extend both dockets by copies of the guard at index 2 under
distinct keys. Development uses 2 extra keys. Reserve 8 and 24 extra keys for
size scaling after the implementation is frozen. These are correlated workloads,
not independent evidence of generalization.

For each size enumerate the empty edit, every eligible singleton, and every
unordered pair of eligible keys (defendant in both readings). Repeat the batch
twice per measurement, test five repetitions and rotate evaluation order.
Report elapsed median and range for first and repeated batches, including
preparation on first use. Compare direct checking, exact edit-list cache,
indexed profile cache, and indexed cache rebuilt between batches.
Run the same validation and output materialization in each arm. Cache scope is
one immutable family, pool, goal, cap, horizon and certificate. No serialization
or shared cache between contexts. Charge misses the original checker cost.
Validate all returned decisions against direct checking, plus every indexed
menu and goal against direct source semantics. Test missing replies, alignment,
duplicates, invalid IDs and stale results separately. Record any discrepancies
and withhold gain claims on failure. Times exclude Lean compilation and printing.
