# GIR prepared support and universal large-instance admission

Exact base #535: f82d7b07d82657525ddc58ef90e0231d298af097. The actual prepare and admittedRun are unchanged.
GirPreparedSupport.lean Git blob 5084de0faba899b2e0d3e6bdc8dc3a63137203ba,
SHA-256 2ecf41976c88f2e851d97e7e2036b64085124a4a5be8d0195c256c2e0330f243.
Local Lean 4.34.1 lean -o succeeded; all 11 printed axiom checks contain
only propext, Classical.choice, Quot.sound or subsets thereof. No sorryAx.
The imported GirPlacementAdmission and GirGeographicCount source blob
hashes match their prior receipts. Replay #535 with GirGeographicCount
and GirPreparedSupport in dependency order.

- occupied_slot_two_colors and occupied_coefficient_distance prove
  actual occupied-slot two-locality and quantitative distance.
- prepared_term_origin and prepared_term_support transfer the results
  through the actual filterMap producing nonzero terms.
- copies_total_length and prepared_length preserve incidence multiplicity;
  edges_bound establishes the 3*n bound.
- support_admitted proves the actual Boolean gate, including the
  aggregate maximum marker degree bound, for a sufficient cap.
- scheduled_support proves the original cap floor(3*a*n/b) for
  local tolerance a/(4*b), with b<=3*a*n. threshold_covers_rounding
  proves this extra inequality above the original paddingThreshold.
- universal_prepared_admission bundles all four actual gates:
  placementOK, balanceOK, globalBudgetOK, supportOK.

This proves that no large-instance validGraph input is refused by the
four structural admission gates under the specified schedule. It does
not prove the computed signed count is nonnegative, correct, or resource
bounded. Small-instance construction, actual hintVector/linearPart
retrieval correspondence, the full valid scheme theorem, and coefficient
semantics remain outstanding. No new counting fallback.
