module

public import Erdos76.Lemma1RangeProps
public import Erdos76.Certs.Lemma1.Layers

@[expose] public section

namespace Erdos76.Certs.Lemma1

open Erdos76.CertStream Erdos76.Lemma1Checker

set_option maxRecDepth 200000

kernel_bool_true lp_n7_a0_s00_c0 : verifyLPWordChunk 7 0 3 7 7 0 5 layer3 (raw_nat_list [0x10002000000, 0xf878381a0c8602411078341007000c0001, 0x10002000001, 0xf878381a0c8602610078301006000c0001, 0x10002000002, 0xf878381a0c86026110782c1005000c0001, 0x10002000003, 0x1108438180a850220f058281208000c0001, 0x10002000004, 0x1108038180b850260e0601c0a00000c0001])

theorem lp_n7_a0_s00_ok : LPRangeVerified 7 0 3 7 7 layer3 0 5 :=
  (lpRangeVerified_of_chunk lp_n7_a0_s00_c0)

end Erdos76.Certs.Lemma1
