module

public import Erdos76.Lemma1RangeProps
public import Erdos76.Certs.Lemma1.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma1

open Erdos76.CertStream Erdos76.Lemma1Checker

set_option maxRecDepth 200000

kernel_bool_true dag_r0_s00_c0 : verifyDAGWordChunk 0 12 12 0 1 layer0 layer1 (raw_nat_list [0x10000001])

theorem dag_r0_s00_ok : DAGRangeVerified 0 12 12 layer0 layer1 0 1 :=
  (dagRangeVerified_of_chunk dag_r0_s00_c0)

end Erdos76.Certs.Lemma1
