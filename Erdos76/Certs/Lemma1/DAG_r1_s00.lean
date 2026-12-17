module

public import Erdos76.Lemma1RangeProps
public import Erdos76.Certs.Lemma1.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma1

open Erdos76.CertStream Erdos76.Lemma1Checker

set_option maxRecDepth 200000

kernel_bool_true dag_r1_s00_c0 : verifyDAGWordChunk 1 12 12 0 1 layer1 layer2 (raw_nat_list [0x210000001, 0x201000001, 0x1320000003])

theorem dag_r1_s00_ok : DAGRangeVerified 1 12 12 layer1 layer2 0 1 :=
  (dagRangeVerified_of_chunk dag_r1_s00_c0)

end Erdos76.Certs.Lemma1
