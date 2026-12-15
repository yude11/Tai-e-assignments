public class Mytest {
    public static void main(String[] args) {
        int a = 0;
        return ;
    }

    int loop() {
        int c = 2;
        while (true) {
            int a = 1;
            int b = a;
//            c-=1;
//            if (c == 0) {
//                break;
//            }
        }
        return 0;
//        int d = 0;
    }

    void deadLoop() {
        int x = 1;
        int y = 0;
        int z = 100;
        while (x > y) {
            use(z);
        }
        dead(); // unreachable branch
    }

    void dead() {
    }

    void use(int n) {
    }

    int branch() {
        int x = 10;
        int y = 1;
        int z;
        if (x > y) {
            z = 100;
        } else {
            z = 200; // unreachable branch
        }
        return z;
    }

    void lookupSwitch() {
        int x = 1;
        int y = x << 3;
        switch (y) {
            case 2:
                use(2);
                break;  // unreachable case
            case 4:
                use(4);
                break; // unreachable case
            case 8:
                use(8);
                break;
            default:
                use(666);
                break; // unreachable case
        }
    }
}