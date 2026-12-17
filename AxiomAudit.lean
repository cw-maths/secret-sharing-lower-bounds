module

import MainTheorems

/-! Human-readable statement and axiom report. The separate automatic audit
checks the transitive dependencies of every declaration in the three libraries. -/

open MainTheorems UniversalClique Foundations

#print AccessStructure
#print Deal
#print Deal.view
#print Private
#print Recovers
#print Deal.Perfect
#print pmfEntropyTerm
#print pmfEntropy
#print Deal.cost
#print Deal.total
#print Deal.joint
#print Deal.Generates
#print family
#print jointFamily
#check private_iff_atoms
#check recovers_iff_support

#check common_setup_from_physical
#print axioms common_setup_from_physical
#check channelExtraction
#print axioms channelExtraction
#check finiteTransfer
#print axioms finiteTransfer
#check cliqueObstruction
#print axioms cliqueObstruction
#check MainTheorems.participant_count
#print axioms MainTheorems.participant_count
#check MainTheorems.access_structure
#print axioms MainTheorems.access_structure
#check MainTheorems.maximum_share_lower_bound
#print axioms MainTheorems.maximum_share_lower_bound
#check MainTheorems.total_share_lower_bound
#print axioms MainTheorems.total_share_lower_bound
#check MainTheorems.lift_size
#print axioms MainTheorems.lift_size
#check MainTheorems.joint_from_total
#print axioms MainTheorems.joint_from_total
#check MainTheorems.joint_participant_count
#print axioms MainTheorems.joint_participant_count
#check MainTheorems.joint_access_structure
#print axioms MainTheorems.joint_access_structure
#check MainTheorems.joint_entropy_lower_bound
#print axioms MainTheorems.joint_entropy_lower_bound
#check MainTheorems.dealer_randomness_lower_bound
#print axioms MainTheorems.dealer_randomness_lower_bound
#check MainTheorems.simultaneous_lower_bounds
#print axioms MainTheorems.simultaneous_lower_bounds
